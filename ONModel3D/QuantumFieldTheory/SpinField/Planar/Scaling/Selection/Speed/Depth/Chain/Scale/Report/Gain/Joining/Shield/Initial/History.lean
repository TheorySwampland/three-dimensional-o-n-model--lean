module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Budget

/-! A single stopped-history approximation gives the required
comparison at the budget for its actual request. Both the level
and the observed alphabet may depend on the request. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Initial

open Filter
open scoped Topology
open UniqueCFT.Report (Law)
open Physical.Cut (Request)

variable {ι : Type*} {l : Filter ι} [l.NeBot]
    {A T : Type} [Fintype A] {M : Layout T} {I : Finset T}
    {D a n : ℕ} {F B c ε y r δ χ α : ℝ} {p q q' : Law A}

def Histories (l : Filter ι) (α : ℝ) (p q q' : Law A) (χ B y r : ℝ) (D n : ℕ) :=
  ∀ f : A → ℝ, (∀ i, f i ∈ Set.Icc 0 1) →
    ∃ x z : ι → ℝ, Tendsto x l (𝓝 (α*p.mean f)) ∧ Tendsto z l (𝓝 (q'.mean f)) ∧
    ∀ᶠ i in l, ∃ (X : Type)
      (S : Truncation X (cap B r n * (q.mean f)^χ) r D n (x i) (z i)), S.cost y ≤ y*r

theorem apply_history (h : Margin D F B (goal c ε) y r)
    (hi : Request M a c ε I δ) (hn : (n:ℝ)+1 ≤ F*I.card)
    (he : Difference q' q (variation B r n) χ) (ht : Histories l α p q q' χ B y r D n) :
    Weighted α p q (δ/8) χ := by
  have hb : 0 ≤ cap B r n := mul_nonneg h.bound (Real.exp_pos _).le
  intro f hf
  exact (weighted h.positive h.radius h.initial h.exponential hb h.later he ht f hf).trans
    (mul_le_mul_of_nonneg_right (capacity h hi hn)
      (Real.rpow_nonneg (q.mean_nonneg (fun i => (hf i).1)) _))

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
