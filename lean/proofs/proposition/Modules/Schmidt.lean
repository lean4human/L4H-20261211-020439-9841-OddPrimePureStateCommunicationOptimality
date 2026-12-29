import Spectrum
import Compress
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

variable [DecidableEq α]

omit [DecidableEq α] in
lemma occ_sum {G : Type} [AddCommMonoid G] (s : α → ℝ) (f : α → G)
    (h : ∀ i, s i = 0 → f i = 0) : ∑ i : occupied s, f i.val = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => s i ≠ 0) f
  have hz : ∑ i : {i : α // ¬ s i ≠ 0}, f i.val = 0 :=
    Finset.sum_eq_zero fun i _ => h _ (not_not.mp i.property)
  rw [hz,add_zero] at he
  exact he

def leftCols (s : α → ℝ) (U : Mat α) : Matrix α (occupied s) ℂ :=
  fun a i => U a i.val
def rightCols (s : α → ℝ) (R : Matrix α β ℂ) : Matrix β (occupied s) ℂ :=
  fun b i => R i.val b / (s i.val : ℂ)

lemma left_iso (s : α → ℝ) {U : Mat α} (hu : Uᴴ * U = 1) :
    (leftCols s U)ᴴ * leftCols s U = 1 := by
  ext i j
  have h := congrArg (fun T : Mat α => T i.val j.val) hu
  simpa only [mul_apply,conjTranspose_apply,Matrix.one_apply,leftCols,Subtype.val_inj] using h

omit [Fintype α] in
lemma right_iso {s : α → ℝ} {R : Matrix α β ℂ}
    (h : R * Rᴴ = diagonal (fun i => (s i : ℂ)^2)) :
    (rightCols s R)ᴴ * rightCols s R = 1 := by
  ext i j
  have he := congrArg (fun T : Mat α => T j.val i.val) h
  simp only [mul_apply,conjTranspose_apply,diagonal_apply,Subtype.val_inj] at he
  simp only [mul_apply,rightCols,conjTranspose_apply,Matrix.one_apply,star_div₀,div_mul_div_comm,
    ← Finset.sum_div]
  have hm (b : β) : star (R i.val b) * R j.val b = R j.val b * star (R i.val b) := mul_comm _ _
  simp only [hm,he]
  by_cases hij : i = j
  · subst j
    have hi : (s i.val : ℂ) ≠ 0 := by exact_mod_cast i.property
    simp [pow_two, hi]
  · simp [hij,Ne.symm hij]

lemma singular_recover {U : Mat α} (hu : U * Uᴴ = 1) {M : Matrix α β ℂ} {s : α → ℝ}
    (h : (Uᴴ * M) * (Uᴴ * M)ᴴ = diagonal (fun i => (s i : ℂ)^2)) (a : α) (b : β) :
    M a b = ∑ i : occupied s, (s i.val : ℂ) * leftCols s U a i * rightCols s (Uᴴ * M) b i := by
  have hm : U * (Uᴴ * M) = M := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  conv_lhs => rw [← hm,mul_apply,← occ_sum s _ (fun i hi => by rw [zero_row h hi,mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (s i.val : ℂ) ≠ 0 := by exact_mod_cast i.property
  unfold leftCols rightCols
  field_simp

lemma schmidt (ψ : α × β → ℂ) (hn : ∑ p, Complex.normSq (ψ p) = 1) :
    ∃ (w : α → ℝ) (s : occupied w → ℝ) (L : Matrix α (occupied w) ℂ)
      (R : Matrix β (occupied w) ℂ), (∀ i, 0 ≤ s i) ∧ (∑ i, s i^2 = 1) ∧
      Lᴴ * L = 1 ∧ Rᴴ * R = 1 ∧ ψ = partner s L R := by
  let M : Matrix α β ℂ := fun a b => star (ψ (a,b))
  obtain ⟨U,w,hu,hv,hw,ht⟩ := spectrum M
  refine ⟨w,fun i => w i.val,leftCols w U,rightCols w (Uᴴ * M),fun i => hw i.val,
    ?_,left_iso w hu,right_iso ht,?_⟩
  · rw [occ_sum w (fun i => w i^2) (fun i hi => by simp [hi]),spec_trace hv ht]
    rw [Fintype.sum_prod_type] at hn
    simpa only [M, Complex.star_def,Complex.normSq_eq_norm_sq,Complex.norm_conj] using hn
  · funext p
    have he := congrArg star (singular_recover hv ht p.1 p.2)
    change star (star (ψ p)) = _ at he
    rw [star_star,star_sum] at he
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    ring

end SC
