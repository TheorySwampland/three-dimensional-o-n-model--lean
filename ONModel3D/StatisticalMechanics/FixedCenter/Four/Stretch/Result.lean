module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch.Coupling
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Result

/-! The high terminal tail after a one-position radial lift, including a vanishing initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch

open MeasureTheory Four.Stream
open Leaf (Side)
open Spot (level value ends atSide)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)
  {C δ s : ℝ} {x x' : Snapshot N V E} {j : Spot.Site V E} {i : Side E}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem tail_zero (u : E → ℝ) (s B : ℝ) (hc : 1 ≤ C) (hr : level G C j x.1 = 0) :
    Spot.tail G u s B j x = 0 := by
  unfold Spot.tail
  refine Crossing.zero G.u G.v u _ B fun i hi => ?_
  rw [amp_zero G hc hr hi, zero_mul]

theorem compare (u : E → ℝ) (hs : 0 < s) (B : ℝ) (j : Spot.Site V E) (h : Spot.Allow C δ)
    (hr : level G C j x.1 ≤ Spot.size C)
    (he : level G C j x'.1 ^ 2 = (1 - δ) * level G C j x.1 ^ 2 + δ)
    (hv : ∀ l, l ≠ j → value G l x'.1 true = value G l x.1 true)
    (hm : x'.2 = x.2)
    (hT : ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (hT' : ∀ i, G.T x'.1 s x'.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    Spot.tail G u s B j x ≤ 8 * Spot.tail G u s (B/4) j x' := by
  rcases (Spot.level_nonneg G h.one j x.1).eq_or_lt with hz|hp
  · rw [tail_zero G u s B h.one hz.symm]
    exact mul_nonneg (by norm_num) (nonneg_tail G u hs _ _ _)
  exact Crossing.compare G.u G.v (coupling G hs h hp hr he hv hm hT hT') u B

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch
end
