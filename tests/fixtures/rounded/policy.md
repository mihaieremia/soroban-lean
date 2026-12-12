For every u32 amount and every u32 rate at most 10000, quote succeeds
and returns (net, charge). The charge is amount times rate divided by
10000 rounded down. Net plus charge must equal amount.
