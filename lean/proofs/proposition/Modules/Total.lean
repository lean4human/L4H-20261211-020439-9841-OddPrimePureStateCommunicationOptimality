import Modes
import Bound
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]


lemma ft_entry (s : ι → ℝ) (A B : X d → Ch ι d) (u : Mode d) (i j : P d) :
    form s (ft (Equiv.refl _) u A) (ft (flip d) u B) i j =
    ∑ x, ∑ y, (phase (Equiv.refl _) u x * phase (flip d) u y) * form s (A x) (B y) i j := by
  unfold form ft
  conv_rhs => simp only [Finset.mul_sum]
  rw [swap4 (fun x y a b => (phase (Equiv.refl _) u x * phase (flip d) u y) *
      ((s a:ℂ) * s b * A x (a,i.1) (b,j.1) * B y (a,i.2) (b,j.2)))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma ft_total (s : ι → ℝ) (A B : X d → Ch ι d) (u : Mode d) (C : Mat (P d)) :
    (form s (ft (Equiv.refl _) u A) (ft (flip d) u B) * C).trace.re =
    ∑ x, ∑ y, ((phase (Equiv.refl _) u x * phase (flip d) u y) *
      (form s (A x) (B y) * C).trace).re := by
  simp only [trace,diag_apply,mul_apply,ft_entry,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,
    mul_assoc]
  rw [swap4]

lemma game_total [DecidableEq ι] {s : ι → ℝ} (hn : ∑ i, s i ^ 2 = 1)
    (A B : X d → Ch ι d) (ha : ∀ x, channel (A x)) (hb : ∀ y, channel (B y))
    {M : Meas d} (hm : valid M) :
    d * (∑ x, ∑ y, ∑ z, (form s (A x) (B y) * M z (win z x y)).trace.re) =
    (d:ℝ)^4 * (d+1) + ∑ u, (form s (ft (Equiv.refl _) u A) (ft (flip d) u B) *
      coeff M u).trace.re := by
  have h (x y : X d) := trace_modes hm _ (form_trace hn (ha x) (hb y)) x y
  rw [Finset.mul_sum]
  simp_rw [show ∀ x, (d:ℝ) * (∑ y, ∑ z, (form s (A x) (B y) * M z (win z x y)).trace.re) =
      ∑ y, (d:ℝ) * (∑ z, (form s (A x) (B y) * M z (win z x y)).trace.re) from
    fun _ => Finset.mul_sum _ _ _, h, Finset.sum_add_distrib, ft_total]
  congr 1
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,
      Nat.cast_mul,X]; ring
  · rw [Finset.sum_comm (f := fun u x => ∑ y,
        ((phase (Equiv.refl _) u x * phase (flip d) u y) *
        (form s (A x) (B y) * coeff M u).trace).re)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma game_upper [Fact (Nat.Prime d)] [DecidableEq ι] (odd : Odd d)
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hn : ∑ i, s i ^ 2 = 1)
    {q : ℝ} (hq : ∀ T : Ch ι d, channel T → mass s T ≤ q)
    (A B : X d → Ch ι d) (ha : ∀ x, channel (A x)) (hb : ∀ y, channel (B y))
    {M : Meas d} (hm : valid M) :
    game (fun x y => form s (A x) (B y)) M ≤ (1 + d * (q / d)) / ((d:ℝ)+1) := by
  have h1 := energy odd (Equiv.refl _) hs hn A ha (fun x => hq _ (ha x))
  have h2 := energy odd (flip d) hs hn B hb (fun y => hq _ (hb y))
  have lt := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    state_bound hs (ft (Equiv.refl _) u A) (ft (flip d) u B) _ (coeff_bound hm u))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at lt
  have hu := lt.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
  have hd : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  unfold game
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc,game_total hn A B ha hb hm,← mul_assoc, mul_add, mul_one, ← mul_assoc,
    mul_div_cancel₀ _ hd.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (d:ℝ)+1 by positivity)]

end SC
