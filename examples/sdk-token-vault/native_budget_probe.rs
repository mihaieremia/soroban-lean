// Appended to the archived budget module to retain the pinned cost schedule.
impl Budget {
    pub(crate) fn sdk_vault_probe_limit_cpu(&self, limit: u64) -> Result<(), HostError> {
        self.with_mut_budget(|mut budget| {
            budget.cpu_insns.reset(limit);
            Ok(())
        })
    }
}
