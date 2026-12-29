import Base
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

variable [DecidableEq α]

abbrev occupied (s : α → ℝ) := {i // s i ≠ 0}

lemma rows {U : Mat α} {M : Matrix α β ℂ}
    {s : α → ℝ} (h : Uᴴ * (M * Mᴴ) * U = diagonal (fun i => (s i : ℂ)^2)) :
    (Uᴴ * M) * (Uᴴ * M)ᴴ = diagonal (fun i => (s i : ℂ)^2) := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← h]
  simp only [Matrix.mul_assoc]

lemma spectrum (M : Matrix α β ℂ) :
    ∃ U : Mat α, ∃ s : α → ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ s i) ∧
      (Uᴴ * M) * (Uᴴ * M)ᴴ = diagonal (fun i => (s i : ℂ)^2) := by
  have h := posSemidef_self_mul_conjTranspose M
  let U : Mat α := h.isHermitian.eigenvectorUnitary
  let s (i : α) := Real.sqrt (h.isHermitian.eigenvalues i)
  refine ⟨U,s,?_,?_,fun i => Real.sqrt_nonneg _,?_⟩
  · exact Unitary.coe_star_mul_self _
  · exact Unitary.coe_mul_star_self _
  · apply rows (U := U)
    have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hs (i : α) : (s i : ℂ)^2 = (h.isHermitian.eigenvalues i : ℂ) := by
      exact_mod_cast Real.sq_sqrt (h.eigenvalues_nonneg i)
    simp only [hs]
    simpa only [Unitary.conjStarAlgAut_apply,Unitary.coe_star,conjTranspose_conjTranspose,
      Function.comp_def,star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal,U] using he

lemma spec_trace {U : Mat α} (hu : U * Uᴴ = 1) {M : Matrix α β ℂ}
    {s : α → ℝ} (h : (Uᴴ * M) * (Uᴴ * M)ᴴ = diagonal (fun i => (s i : ℂ)^2)) :
    ∑ i, s i ^ 2 = ∑ a, ∑ b, Complex.normSq (M a b) := by
  have he : (diagonal (fun i => (s i : ℂ)^2)).trace = (M * Mᴴ).trace := by
    rw [← h,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      trace_mul_cycle,← Matrix.mul_assoc,hu,Matrix.one_mul]
  apply Complex.ofReal_injective
  simpa only [trace_diagonal,trace,diag_apply,diagonal_apply_eq,mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_sum,Complex.ofReal_pow] using he

omit [Fintype α] in
lemma zero_row {R : Matrix α β ℂ} {s : α → ℝ}
    (h : R * Rᴴ = diagonal (fun i => (s i : ℂ)^2)) {i : α} (hi : s i = 0) (b : β) :
    R i b = 0 := by
  have he := congrArg Complex.re (congrArg (fun T : Mat α => T i i) h)
  simp only [mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, diagonal_apply_eq,hi,Complex.ofReal_zero] at he
  have hz : ∑ x, Complex.normSq (R i x) = 0 := by simpa using he
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ => Complex.normSq_nonneg _).mp hz b (Finset.mem_univ _))

end SC
