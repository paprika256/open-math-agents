import OMAReductions.R_oeis_a236374_R1

-- Credit: @paprika256
-- uses note #876221
namespace OMA.A236374

-- Entry i gives a witness for n = i + 32.
def witness (i : Fin 69) : ℕ :=
  #[8, 13, 1, 2, 4, 3, 4, 22, 6, 21, 12, 3, 4, 1, 2, 23, 28, 8,
    15, 1, 2, 12, 6, 2, 22, 42, 7, 11, 5, 16, 22, 3, 4, 10, 6, 1,
    2, 4, 22, 6, 16, 9, 23, 7, 20, 9, 14, 27, 5, 17, 14, 8, 44,
    10, 16, 5, 16, 9, 8, 18, 10, 5, 12, 6, 8, 17, 10, 15, 12][i.val]'i.isLt

set_option maxRecDepth 65536 in
theorem certificate : ∀ i : Fin 69, 0 < witness i ∧ witness i < i.val + 32 ∧
    OMA.S_oeis_a236374.Good (i.val + 32) (witness i) := by
  simp only [OMA.S_oeis_a236374.Good, Nat.prime_def_minFac]
  decide +kernel

end OMA.A236374

theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hn hmin
  let i : Fin 69 := ⟨n - 32, by omega⟩
  have hi : i.val + 32 = n := by dsimp [i]; omega
  exact ⟨OMA.A236374.witness i, hi ▸ OMA.A236374.certificate i⟩
