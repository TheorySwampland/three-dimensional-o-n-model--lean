module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Item
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass from unweighted graph estimates on registered terms to the
sum estimate needed for one nonsingleton input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {G : Finset X → Type*} {H : Finset Y → Type*}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℝ (H s)]
    {c : Canvas X} {d : Canvas Y}
    (A : ↥(c.space ℝ G) →L[ℝ] ↥(d.space ℝ H))
    {D : ℝ} {N : Y → Finset X}

variable {J : Type*} {b p d₀ γ B C L c₀ : ℝ}

omit [Fintype X] [Fintype Y] [∀ s, NormedSpace ℝ (G s)] [∀ s, NormedSpace ℝ (H s)] in
theorem payment {t : Finset X} {x : G t} (j : Finset J) (r : J → Finset Y)
    (a : ∀ i, H (r i)) (w : J → ℝ)
    (wh : ∀ i ∈ j, 0 ≤ w i)
    (ha : ∀ i ∈ j, ‖a i‖ ≤ Price.weight b p B (r i).card * w i)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hd : d₀+γ ≤ p) (he : b^(d₀+γ) * exp (-c₀*b) ≤ 1)
    (ht : 2 ≤ t.card)
    (hs : ∀ i ∈ j, (t.card:ℝ) ≤ c₀*b → (r i).card ≤ 1)
    (hc : ∀ i ∈ j, (B+2)*(r i).card + (C+2)*t.card ≤ B*t.card/4 + D)
    (hg : 0 ≤ B)
    (hcost : Price.weight b p B t.card * ∑ i ∈ j, w i ≤
      L*(b^d₀ * exp (C*t.card))*‖x‖) :
    ∑ i ∈ j, ‖a i‖ ≤ L*exp D * b^(-γ)*‖x‖ := by
  have hb' := zero_lt_one.trans_le hb
  let z := b^d₀ * exp (C*t.card)
  have hz : 0 < z := by unfold z; positivity
  apply le_of_mul_le_mul_right _ hz
  rw [sum_mul]
  refine le_trans (b := ∑ i ∈ j, exp D*b^(-γ) * Price.weight b p B t.card * w i) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    refine (mul_le_mul_of_nonneg_right (ha i hi) hz.le).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Price.discount hb hp hd he ht (hs i hi)
      (Price.slack hg (hc i hi))) (wh i hi)
  rw [← mul_sum,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ exp D*b^(-γ))).trans_eq ?_
  unfold z
  ring

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
