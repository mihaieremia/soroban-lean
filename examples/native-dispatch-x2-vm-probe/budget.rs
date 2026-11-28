// Appended to the archived budget module for test setup and observations.
impl Budget {
    pub(crate) fn native_x2_probe_reset_cpu(&self, limit: u64) -> Result<(), HostError> {
        self.with_mut_budget(|mut budget| {
            budget.cpu_insns.reset(limit);
            Ok(())
        })
    }

    pub(crate) fn native_x2_probe_meter_calls(&self) -> Result<u32, HostError> {
        Ok(self.0.try_borrow_or_err()?.tracker.meter_count)
    }
}
