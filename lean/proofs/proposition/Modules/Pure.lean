import Target
import Total
import Overlap
import Achieve
import Schmidt
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

variable [DecidableEq α] [DecidableEq β] [DecidableEq ι]

lemma pure_game [Fact (Nat.Prime d)] (odd : Odd d) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hn : ∑ i, s i^2 = 1) (U : Matrix α ι ℂ) (V : Matrix β ι ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) : goal (partner s U V) d := by
  obtain ⟨T,ht,hq⟩ := max_mass s d
  have ht' := channel_bar ht
  obtain ⟨A,ha,ea⟩ := extend hu ht
  obtain ⟨B,hb,eb⟩ := extend hv ht'
  refine ⟨mass s T / d, ⟨⟨A,B,ha,hb,?_⟩,?_⟩,⟨?_,?_⟩⟩
  · rw [transfer,ea,eb,ov_bar]
  · rintro _ ⟨C,D,hc,hd,rfl⟩
    rw [transfer]
    apply (overlap_le hs _ _).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    linarith only [hq _ (pull_channel hu hc), hq _ (pull_channel hv hd)]
  · choose A' ha' ea' using fun x => extend hu (twist_channel ht x)
    choose B' hb' eb' using fun y => extend hv (twist_channel ht' y)
    refine ⟨A',B',readBell,ha',hb',bell_valid,?_⟩
    simp only [transfer,ea',eb']
    rw [achieve odd hn ht ht',ov_bar]
  · rintro _ ⟨C,D,M,hc,hd,hm,rfl⟩
    simp only [transfer]
    exact game_upper odd hs hn hq _ _ (fun x => pull_channel hu (hc x))
      (fun y => pull_channel hv (hd y)) hm

lemma pure_any [Fact (Nat.Prime d)] (odd : Odd d) (ψ : α × β → ℂ)
    (hn : ∑ p, Complex.normSq (ψ p) = 1) : goal ψ d := by
  obtain ⟨_,s,U,V,hs,ht,hu,hv,rfl⟩ := schmidt ψ hn
  exact pure_game odd s hs ht U V hu hv
end SC
