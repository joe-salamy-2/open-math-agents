import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H1 := by
  intro n p i hip hin h
  rw [← h]
  refine ⟨n / p, ?_⟩
  rw [Nat.sub_eq_iff_eq_add (Nat.mod_le n p)]
  exact (Nat.div_add_mod n p).symm
