import OMAReductions.R_oeis_a249903_R2

-- This simplifies @loopstudioapp's argument: split directly on the divisibility
-- of the two primes, with no separate case split on the residue of n.
theorem OMA.solution : OMA.R_oeis_a249903_R2.H2 := by
  intro n hn hm hp
  by_contra h
  rcases (show 3 ∣ 2*n-1 ∨ 3 ∣ 2*n+1 by
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h <;> omega) with h | h
  · have := hm.eq_one_or_self_of_dvd 3 h
    omega
  · have := hp.eq_one_or_self_of_dvd 3 h
    omega
