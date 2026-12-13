load: Return the smaller input.
spaces: Return the number of unoccupied berths, zero if booked is at least capacity, otherwise capacity minus booked. This must succeed on all inputs.
handling: When the total fits in u32, return the base charge plus twice the number of containers.
reserve: Each successful reservation requires authorization by the carrier and sets that carrier's persistent berth count to count.
reserved: Return the carrier's persistent berth count or zero when absent, leaving storage unchanged.
