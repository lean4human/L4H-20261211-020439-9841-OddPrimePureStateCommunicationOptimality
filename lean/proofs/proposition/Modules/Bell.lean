import Lines
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open AddChar
abbrev valD (i : Fin d) := ZMod.finEquiv d i
def dif (i : P d) := valD i.1 - valD i.2

def bellVec (h : X d) (i : P d) := if h.1 = dif i then χ (valD i.1 * h.2) else 0

def bell (h : X d) : Mat (P d) :=
  ((d:ℂ)⁻¹) • vecMulVec (bellVec h) (star (bellVec h))

lemma bell_psd (h : X d) : (bell h).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by positivity : (0:ℂ) ≤ (d:ℂ)⁻¹)

lemma bell_entry (h : X d) (i j : P d) :
    bell h i j = if h.1 = dif i ∧ h.1 = dif j
      then (d:ℂ)⁻¹ * χ ((valD i.1 - valD j.1) * h.2) else 0 := by
  simp only [bell,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.star_apply,bellVec]
  by_cases hi : h.1 = dif i
  · rw [ite_eq_left hi]
    by_cases hj : h.1 = dif j
    · rw [ite_eq_left hj,ite_eq_left (And.intro hi hj),Complex.star_def,← map_neg_eq_conj,
        ← map_add_eq_mul, sub_mul,sub_eq_add_neg]
    · rw [ite_eq_right hj,ite_eq_right (fun h => hj h.2),star_zero,mul_zero,mul_zero]
  · simp only [hi, false_and,ite_false,zero_mul,mul_zero]

lemma bell_sum : ∑ h : X d, bell h = 1 := by
  ext i j
  have h1 (a : ZMod d) :
      ∑ b, bell (a,b) i j =
      if a = dif i ∧ a = dif j then
        (if i.1 = j.1 then (1:ℂ) else 0) else 0 := by
    by_cases he : a = dif i ∧ a = dif j
    · simp only [bell_entry,ite_eq_left he, ← Finset.mul_sum, chi_sum,sub_eq_zero,
        valD, (ZMod.finEquiv d).injective.eq_iff]
      simp [mul_ite,NeZero.ne d]
    · simp only [bell_entry,ite_eq_right he,Finset.sum_const_zero]
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,h1,Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (dif i) (Finset.mem_univ _) (by
    intro a _ ha; simp [ha])]
  by_cases he : i.1 = j.1
  · have heq : dif i = dif j ↔ i = j := by
      simp only [dif,he,sub_right_inj,valD,(ZMod.finEquiv d).injective.eq_iff]
      exact ⟨fun e => Prod.ext he e,fun e => congrArg Prod.snd e⟩
    simp [he,heq]
  · have hn : i ≠ j := fun e => he (congrArg Prod.fst e)
    simp [he,hn]

def readBell : Meas d := fun z c => ∑ h, if line z h = c then bell h else 0

lemma bell_valid : valid (readBell : Meas d) := by
  constructor
  · intro z c
    apply nonneg_iff_posSemidef.mp
    apply Finset.sum_nonneg
    intro h _
    split
    · exact (bell_psd h).nonneg
    · exact le_rfl
  · intro z
    unfold readBell
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq,bell_sum]

lemma zero_setting [Fact (Nat.Prime d)] (odd : Odd d) :
    ∑ z : Z d, readBell z 0 = (1 : Mat (P d)) + (d:ℂ) • bell 0 := by
  have h (x : X d) :
      ∑ z, (if line z x = 0 then bell x else 0) = bell x + if x = 0 then (d:ℂ) • bell 0 else 0 := by
    have hz (z : Z d) : line z (0:X d) = 0 := by cases z <;> simp [line]
    have hh := congrArg (fun r : ℂ => r • bell x) (line_count odd x 0)
    simp only [hz, Finset.sum_smul, ite_smul, one_smul, zero_smul, add_smul] at hh
    rw [hh]
    split <;> simp_all
  unfold readBell
  rw [Finset.sum_comm]
  simp only [h,Finset.sum_add_distrib, bell_sum,Fintype.sum_ite_eq']

end SC
