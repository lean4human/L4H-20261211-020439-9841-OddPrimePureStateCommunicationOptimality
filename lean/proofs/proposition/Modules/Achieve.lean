import Weyl
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open AddChar
lemma read_move (x y : X d) (z : Z d) (i j : P d) :
    readBell z (win z x y) (move x y i) (move x y j) =
      χ (angle x y i j) * readBell z 0 i j := by
  unfold readBell
  have he : win z x y = line z (label x y) := by rw [win_line,label,line_add]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (label x y))]
  simp only [Matrix.sum_apply,Finset.mul_sum,Equiv.coe_addRight,he,line_add,add_eq_right]
  refine Finset.sum_congr rfl fun h _ => ?_
  split
  · exact bell_move x y h i j
  · simp

lemma equal_win (s : ι → ℝ) (A B : Ch ι d) (x y : X d) (z : Z d) :
    (form s (twist x A) (twist y B) * readBell z (win z x y)).trace =
    (form s A B * readBell z 0).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  rw [← (move x y).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (move x y).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_move,read_move,mul_mul_mul_comm,← map_add_eq_mul,
    show angle x y i j + angle x y j i = 0 by unfold angle; ring,map_zero_eq_one,one_mul]

lemma tr_zero (D : Mat (P d)) :
    (D * ((d:ℂ) • bell 0)).trace = ∑ i : Fin d, ∑ j : Fin d, D (i,i) (j,j) := by
  have h (i j : P d) : ((d:ℂ) • bell 0) i j =
      if i.1 = i.2 ∧ j.1 = j.2 then (1:ℂ) else 0 := by
    simp [Matrix.smul_apply,bell_entry,dif,valD,eq_comm (a := (0:ZMod d)),
      (ZMod.finEquiv d).injective.eq_iff,sub_eq_zero,mul_ite,NeZero.ne d]
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,h]
  simp [ite_and,mul_ite]

lemma achieve [Fact (Nat.Prime d)] [DecidableEq ι] (odd : Odd d)
    {s : ι → ℝ} (hn : ∑ i, s i ^ 2 = 1) {A B : Ch ι d}
    (ha : channel A) (hb : channel B) :
    game (fun x y => form s (twist x A) (twist y B)) readBell =
      (1 + d * ov (form s A B)) / ((d:ℝ)+1) := by
  have hw : ∑ z, (form s A B * readBell z 0).trace.re = 1 + d * ov (form s A B) := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, zero_setting odd, mul_add,
      mul_one,trace_add,form_trace hn ha hb,tr_zero,Complex.add_re,Complex.one_re,
      ov,mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne d))]
  simp only [game,equal_win,hw,Finset.sum_const,Finset.card_univ,X,Fintype.card_prod,
    ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  have hd : (0:ℝ) < d := by exact_mod_cast (NeZero.pos d)
  field_simp

end SC
