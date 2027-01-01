module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A term with two collections of at most k microscopic weights has a price independent of the number of unobserved letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open scoped Classical Topology

open Filter Metric
variable {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

theorem JetPair.one (k : ℕ) (he : 0 ≤ E) : JetPair k E 1 1 1 := by
  refine ⟨zero_le_one,analyticAt_const,analyticAt_const,fun i _ => ?_⟩
  have hh : ‖coeff 1 i‖ ≤ 1 := by
    change ‖coeff (fun _ => (1:ℂ)) i‖ ≤ 1
    rw [coeff,iteratedDeriv_const]
    by_cases hi : i = 0 <;> simp [hi]
  exact ⟨hh,hh,by simpa using he⟩

def polyCost (k : ℕ) (B : ℝ) := 2*(k+1:ℝ)*B

theorem JetPair.product {I : Type} (S : Finset I) {f g : I → ℂ → ℂ} (he : 0 ≤ E)
    (h : ∀ i ∈ S, JetPair k E B (f i) (g i)) :
    JetPair k E (polyCost k B ^ S.card) (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => rw [card_empty,pow_zero,prod_empty,prod_empty]; exact JetPair.one _ he
  | @insert x S hx ih =>
    rw [prod_insert hx,prod_insert hx,card_insert_of_notMem hx,pow_succ']
    exact (h x (mem_insert_self ..)).mul (ih (fun y hy => h y (mem_insert_of_mem hy))) he

theorem JetPair.mono (h : JetPair k E B f g) (he : 0 ≤ E) (hc : B ≤ C) :
    JetPair k E C f g := by
  refine ⟨h.nonneg.trans hc,h.first,h.second,fun i hi => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h.cap i hi
  exact ⟨h₁.trans hc,h₂.trans hc,h₃.trans (mul_le_mul_of_nonneg_right hc he)⟩

theorem JetPair.dist (h : JetPair k E B f g) (hi : i ≤ k) :
    |jet f i - jet g i| ≤ B*E := by
  rw [jet,jet,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (h.cap i hi).2.2

def baseCost (k : ℕ) (B : ℝ) := 2*(k+1:ℝ) * polyCost k B ^ k * polyCost k B ^ k

theorem poly_one (k : ℕ) (hb : 1 ≤ B) : 1 ≤ polyCost k B := by
  unfold polyCost
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    one_le_two (by simp)) hb

theorem baseCost_pos (k : ℕ) (hb : 1 ≤ B) : 0 < baseCost k B := by
  have ht := zero_lt_one.trans_le (poly_one k hb)
  unfold baseCost
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
