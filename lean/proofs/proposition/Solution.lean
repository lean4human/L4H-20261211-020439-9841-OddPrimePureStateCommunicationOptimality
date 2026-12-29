import Target
import Pure

theorem wishpool_solution : wishpool_target_prop := by
  intro d prime odd
  let : NeZero d := ⟨prime.ne_zero⟩
  let : Fact (Nat.Prime d) := ⟨prime⟩
  dsimp only
  intro m n _ _ ψ hn
  have h := SC.pure_any odd ψ hn
  simp only [SC.goal,SC.valid,and_assoc] at h
  exact h
