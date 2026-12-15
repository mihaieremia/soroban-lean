#!/usr/bin/env bash
set -euo pipefail

# Soroban Lean (`srbl`) silent installer for macOS and Linux.
# Installs an isolated Python venv, `soroban-lean` checkout, Lean `.olean`
# cache, optional prebuilt `charon` + `aeneas` binaries, and a self-contained
# `~/.srbl/bin/srbl` launcher.

PREFIX="${SRBL_INSTALL_PREFIX:-$HOME/.srbl}"
REPO="${SRBL_REPO:-https://github.com/mihaieremia/soroban-lean.git}"
REF="${SRBL_REF:-main}"
RELEASE_TAG="${SRBL_RELEASE_TAG:-}"
SKIP_LEAN_BUILD=0
NO_PATH=0
UNINSTALL=0

usage() {
  cat <<'EOF'
Usage: install.sh [OPTIONS]

Options:
  --prefix DIR         Install prefix (default: ~/.srbl)
  --ref REF            Git branch, tag, or commit to install (default: main)
  --repo URL           Git repository URL or local path
  --release-tag TAG    GitHub release tag for prebuilt charon/aeneas/olean tarballs
  --skip-lean-build    Skip `lake build` for SorobanLean and aeneas-bridge
  --no-path            Do not modify ~/.zshrc or ~/.bashrc
  --uninstall          Remove the install prefix and exit
  -h, --help           Show this help message
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --prefix)
      PREFIX="$2"
      shift 2
      ;;
    --ref)
      REF="$2"
      shift 2
      ;;
    --repo)
      REPO="$2"
      shift 2
      ;;
    --release-tag)
      RELEASE_TAG="$2"
      shift 2
      ;;
    --skip-lean-build)
      SKIP_LEAN_BUILD=1
      shift
      ;;
    --no-path)
      NO_PATH=1
      shift
      ;;
    --uninstall)
      UNINSTALL=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "install.sh: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

log() {
  printf '[srbl-install] %s\n' "$*"
}

warn() {
  printf '[srbl-install] warning: %s\n' "$*" >&2
}

die() {
  printf '[srbl-install] error: %s\n' "$*" >&2
  exit 1
}

if [ "$UNINSTALL" -eq 1 ]; then
  if [ -d "$PREFIX" ]; then
    rm -rf "$PREFIX"
    log "Removed $PREFIX"
  else
    log "Nothing to remove at $PREFIX"
  fi
  exit 0
fi

detect_platform() {
  local os arch
  case "$(uname -s)" in
    Darwin) os="darwin" ;;
    Linux) os="linux" ;;
    *) die "unsupported OS: $(uname -s)" ;;
  esac
  case "$(uname -m)" in
    arm64|aarch64) arch="arm64" ;;
    x86_64|amd64) arch="x86_64" ;;
    *) die "unsupported architecture: $(uname -m)" ;;
  esac
  printf '%s-%s' "$os" "$arch"
}

PLATFORM="$(detect_platform)"
log "Detected platform: $PLATFORM"

for cmd in git curl tar; do
  command -v "$cmd" >/dev/null 2>&1 || die "required command not found: $cmd"
done

PYTHON_BIN="${SRBL_PYTHON:-python3}"
command -v "$PYTHON_BIN" >/dev/null 2>&1 || die "python3 (>= 3.10) is required"
"$PYTHON_BIN" -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 10) else 1)' \
  || die "python3 >= 3.10 is required (found $("$PYTHON_BIN" --version 2>&1))"

# Ensure Rust (rustup) + Soroban wasm targets if missing.
if ! command -v cargo >/dev/null 2>&1 && [ -x "$HOME/.cargo/bin/cargo" ]; then
  export PATH="$HOME/.cargo/bin:$PATH"
fi
if ! command -v cargo >/dev/null 2>&1; then
  log "Installing rustup (Rust toolchain)..."
  curl -fsSL https://sh.rustup.rs | sh -s -- -y --no-modify-path
  export PATH="$HOME/.cargo/bin:$PATH"
fi
if command -v rustup >/dev/null 2>&1; then
  rustup target add wasm32v1-none wasm32-unknown-unknown >/dev/null 2>&1 || true
fi

# Ensure Lean 4 (elan) if missing.
if ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  log "Installing elan (Lean 4 toolchain manager)..."
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --no-modify-path --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi

mkdir -p "$PREFIX/bin"

HOME_DIR="$PREFIX/home"
VENV_DIR="$PREFIX/venv"

# Clone or update soroban-lean into $PREFIX/home.
if [ -d "$HOME_DIR/.git" ]; then
  log "Updating soroban-lean in $HOME_DIR ($REF)..."
  git -C "$HOME_DIR" remote set-url origin "$REPO"
  git -C "$HOME_DIR" fetch --depth 1 origin "$REF"
  git -C "$HOME_DIR" checkout -q FETCH_HEAD
else
  log "Cloning soroban-lean ($REF) into $HOME_DIR..."
  rm -rf "$HOME_DIR"
  git clone --depth 1 --branch "$REF" "$REPO" "$HOME_DIR" \
    || { git clone "$REPO" "$HOME_DIR" && git -C "$HOME_DIR" checkout -q "$REF"; }
fi

# Helper to download optional GitHub Release tarballs when --release-tag is set.
download_release_asset() {
  local asset="$1" dest="$2"
  [ -n "$RELEASE_TAG" ] || return 1
  local url="https://github.com/mihaieremia/soroban-lean/releases/download/${RELEASE_TAG}/${asset}"
  local tmp
  tmp="$(mktemp)"
  if curl -fsSL "$url" -o "$tmp" 2>/dev/null; then
    tar -xzf "$tmp" -C "$dest"
    rm -f "$tmp"
    return 0
  fi
  rm -f "$tmp"
  return 1
}

# Install charon + aeneas into $PREFIX/bin if provided or available.
install_aeneas_tools() {
  if [ -n "${SRBL_AENEAS_DIR:-}" ] && [ -x "$SRBL_AENEAS_DIR/aeneas" ] && [ -x "$SRBL_AENEAS_DIR/charon" ]; then
    ln -sf "$SRBL_AENEAS_DIR/aeneas" "$PREFIX/bin/aeneas"
    ln -sf "$SRBL_AENEAS_DIR/charon" "$PREFIX/bin/charon"
    log "Linked charon + aeneas from SRBL_AENEAS_DIR=$SRBL_AENEAS_DIR"
    return 0
  fi
  if [ -x "$PREFIX/bin/aeneas" ] && [ -x "$PREFIX/bin/charon" ]; then
    return 0
  fi
  if download_release_asset "srbl-aeneas-${PLATFORM}.tar.gz" "$PREFIX/bin"; then
    chmod +x "$PREFIX/bin/aeneas" "$PREFIX/bin/charon" 2>/dev/null || true
    log "Installed prebuilt charon + aeneas for $PLATFORM"
    return 0
  fi
  local found_aeneas found_charon
  found_aeneas="$(command -v aeneas 2>/dev/null || true)"
  found_charon="$(command -v charon 2>/dev/null || true)"
  if [ -n "$found_aeneas" ] && [ -n "$found_charon" ]; then
    ln -sf "$found_aeneas" "$PREFIX/bin/aeneas"
    ln -sf "$found_charon" "$PREFIX/bin/charon"
    log "Linked charon + aeneas from PATH"
    return 0
  fi
  warn "charon/aeneas binaries not found for $PLATFORM; place them in $PREFIX/bin or set SRBL_AENEAS_DIR before running 'srbl repo'"
  return 0
}

install_aeneas_tools

# Build or unpack Lean `.olean` caches.
if [ "$SKIP_LEAN_BUILD" -eq 0 ]; then
  if download_release_asset "srbl-olean-${PLATFORM}.tar.gz" "$HOME_DIR"; then
    log "Unpacked prebuilt Lean .olean cache"
  elif command -v lake >/dev/null 2>&1; then
    log "Building Lean library (SorobanLean + aeneas-bridge)..."
    (cd "$HOME_DIR" && lake build)
    (cd "$HOME_DIR/aeneas-bridge" && lake build SorobanLeanAeneas)
  else
    warn "lake not found; skipping Lean build"
  fi
else
  log "Skipping Lean build (--skip-lean-build)"
fi

# Create isolated Python venv and install `srbl`.
log "Installing srbl CLI into $VENV_DIR..."
rm -rf "$VENV_DIR"
"$PYTHON_BIN" -m venv "$VENV_DIR"
"$VENV_DIR/bin/python" -m pip install --no-deps --quiet "$HOME_DIR/cli"

# Write self-contained launcher.
cat > "$PREFIX/bin/srbl" <<EOF
#!/usr/bin/env bash
set -euo pipefail
export SRBL_HOME="\${SRBL_HOME:-$HOME_DIR}"
export RUSTC_WRAPPER=""
export PATH="$PREFIX/bin:\$HOME/.elan/bin:\$HOME/.cargo/bin:\$PATH"
exec "$VENV_DIR/bin/srbl" "\$@"
EOF
chmod +x "$PREFIX/bin/srbl"

# Add $PREFIX/bin to shell profiles unless --no-path.
if [ "$NO_PATH" -eq 0 ]; then
  PATH_LINE="export PATH=\"$PREFIX/bin:\$PATH\""
  for rc in "$HOME/.zshrc" "$HOME/.bashrc"; do
    if [ -f "$rc" ] || [ "$rc" = "$HOME/.zshrc" ] && [ "${PLATFORM%%-*}" = "darwin" ]; then
      touch "$rc"
      if ! grep -Fq "$PREFIX/bin" "$rc" 2>/dev/null; then
        printf '\n# Added by soroban-lean installer\n%s\n' "$PATH_LINE" >> "$rc"
        log "Added $PREFIX/bin to $rc"
      fi
    fi
  done
fi

log "Running srbl doctor..."
"$PREFIX/bin/srbl" doctor --json >/dev/null 2>&1 || "$PREFIX/bin/srbl" doctor || true

cat <<EOF

Installed srbl to $PREFIX/bin/srbl (SRBL_HOME=$HOME_DIR)

Next steps:
  export PATH="$PREFIX/bin:\$PATH"   # or open a new shell
  srbl doctor
  srbl repo --workspace /path/to/soroban-repo --mode offline --out ./srbl-report --json
EOF
