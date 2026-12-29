import Base
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open scoped Matrix.Norms.Elementwise

omit [Fintype ι] in
lemma psd_pair {A : Mat ι} (h : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  let f : Fin 2 → ι := ![i, j]
  have he := (h.submatrix f).det_nonneg
  rw [det_fin_two] at he
  change 0 ≤ A i i * A j j - A i j * A j i at he
  rw [← h.isHermitian.apply j i, Complex.star_def, Complex.mul_conj] at he
  have hi := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).2
  simpa only [Complex.sub_re, Complex.mul_re, ← hi, zero_mul, sub_zero, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, sub_nonneg] using (Complex.nonneg_iff.mp he).1

variable [DecidableEq ι]

omit [Fintype ι] [NeZero d] in
lemma entry_bound {A : Ch ι d} (h : channel A) (a b : ι × Fin d) : ‖A a b‖ ≤ 1 := by
  have hi (x : ι × Fin d) : (A x x).re ≤ 1 := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => (A (x.1,i) (x.1,i)).re)
      (fun i _ => (Complex.nonneg_iff.mp h.1.diag_nonneg).1) (Finset.mem_univ x.2)
    simpa only [← Complex.re_sum,h.2,ite_true, eq_self,Complex.one_re] using hle
  have he := (psd_pair h.1 a b).trans (mul_le_mul (hi a) (hi b)
    (Complex.nonneg_iff.mp h.1.diag_nonneg).1 zero_le_one)
  nlinarith

lemma channels_compact (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) [NeZero d] :
    IsCompact {A : Ch ι d | channel A} := by
  refine (isCompact_closedBall (0 : Ch ι d) 1).of_isClosed_subset ?_ ?_
  · have h : IsClosed {A : Ch ι d | 0 ≤ A} := isClosed_le continuous_const continuous_id
    simp only [channel, ← Matrix.nonneg_iff_posSemidef, Set.ofPred_and, Set.ofPred_forall]
    refine h.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ?_ continuous_const)
    fun_prop
  · intro A hA
    rw [Metric.mem_closedBall,dist_zero_right, Matrix.norm_le_iff zero_le_one]
    exact entry_bound hA

lemma channel_id (ι : Type) [DecidableEq ι] (d : ℕ) [NeZero d] :
    channel (((d : ℂ)⁻¹) • (1 : Ch ι d)) := by
  constructor
  · exact PosSemidef.one.smul (by exact inv_nonneg.mpr (Nat.cast_nonneg d))
  · intro a b
    by_cases hab : a = b
    · simp [hab,one_apply,NeZero.ne d]
    · simp [one_apply,hab]

lemma max_mass (s : ι → ℝ) (d : ℕ) [NeZero d] :
    ∃ A : Ch ι d, channel A ∧ ∀ B : Ch ι d, channel B → mass s B ≤ mass s A := by
  have hc : Continuous (mass s : Ch ι d → ℝ) := by unfold mass; fun_prop
  obtain ⟨A,hA,hm⟩ := (channels_compact ι d).exists_isMaxOn ⟨_,channel_id ι d⟩ hc.continuousOn
  exact ⟨A,hA,fun B hB => hm hB⟩

def bar (A : Ch ι d) : Ch ι d := fun i j => star (A i j)

omit [Fintype ι] [NeZero d] in
lemma channel_bar {A : Ch ι d} (h : channel A) : channel (bar A) := by
  have he : bar A = Aᵀ := by ext i j; exact h.1.isHermitian.apply j i
  rw [he]
  refine ⟨h.1.transpose, fun a b => ?_⟩
  simp only [transpose_apply, h.2, eq_comm]

end SC
