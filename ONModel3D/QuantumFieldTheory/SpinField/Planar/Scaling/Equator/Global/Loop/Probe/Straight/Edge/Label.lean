module

public import UniqueCFT.Entropy.Inner.Polygon.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition

/-! The side variation at any positive spacing. Only the side length at
the comparison point needs to be positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


theorem regular (hs : StripEntropy S M) (hn : 2 ≤ n)
    (hw : 0 < w) (hr : 0 < r)
    (he : ∀ x ∈ Leakage.labels, w*r/16 ≤ side n (radius n w x r) r ∧
      side n (radius n w x r) r ≤ w*r) :
    AbsolutelyContinuousOnInterval (labelCost S n w r) (1/16) (1/12) :=
  average_ac hs.site n r (side_affine n w r) (sideSpeed_pos hn hw hr).le
    (by norm_num) (show 0 < w*r/16 by positivity) (by linarith only [mul_pos hw hr]) he

/-- The affine change of variable in the side quotient. -/
theorem initial_le (hs : StripEntropy S M) (hn : 2 ≤ n)
    (hw : 0 < w) (hr : 0 < r) (hp : 0 < side n (radius n w x r) r)
    (hd : DifferentiableAt ℝ (labelCost S n w r) x) :
    n * sideSpeed n w r * initialSlope S (rounded n (side n (radius n w x r) r) r) ≤
      deriv (labelCost S n w r) x := by
  let l := side n (radius n w x r) r
  let k := sideSpeed n w r
  have hk : 0 < k := sideSpeed_pos hn hw hr
  have hd' := hasDerivWithinAt_iff_tendsto_slope.mp
    (hd.hasDerivAt.hasDerivWithinAt (s := Ici x))
  rw [Ici_sdiff_left] at hd'
  have hu : Tendsto (fun y : ℝ => k * (y-x)) (𝓝[>] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh := (continuous_const.mul (continuous_id.sub continuous_const) :
        Continuous (fun y => k * (y-x))).continuousWithinAt (s := Ioi x) (x := x)
      simpa using! hh.tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hk (sub_pos.mpr hy)
  let D := initialSlope S (rounded n l r)
  have hh : Tendsto (fun d : ℝ => n*k*d) (𝓝[<] D) (𝓝 (n*k*D)) :=
    tendsto_const_nhds.mul nhdsWithin_le_nhds
  refine le_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd₁ : d < D)
  refine ge_of_tendsto hd' ?_
  filter_upwards [hu.eventually (side_quotient hs hp n r hd₁),self_mem_nhdsWithin]
    with y hy (hy' : x < y)
  have he : l + k*(y-x) = side n (radius n w y r) r := by
    unfold l k
    rw [← side_affine,add_sub_cancel]
  rw [he, le_div_iff₀ (mul_pos hk (sub_pos.mpr hy'))] at hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy')]
  exact le_trans (le_of_eq (by ring)) hy

theorem gap_le (hD : ∀ t, Tube.reading S t ∈ Icc 0 D) (hr : 0 < r)
    (hx : x ∈ Leakage.labels) (hq : r ≤ radius n w x r) :
    (n:ℝ) * w * r * stripGap S (2 * radius n w x r) ≤ 16*D := by
  have hg := hD (log (radius n w x r))
  rw [Tube.reading, exp_log (hr.trans_le hq)] at hg
  have he : x * ((n:ℝ)*w*r * stripGap S (2 * radius n w x r)) ∈ Icc 0 D := by
    rw [← mul_assoc,show x * (n*w*r) = radius n w x r by unfold radius; ring]
    exact hg
  have hx' : 1/16 ≤ x := hx.1
  have hu := nonneg_of_mul_nonneg_right he.1 ((by norm_num : (0:ℝ) < 1/16).trans_le hx')
  linarith only [mul_le_mul_of_nonneg_right hx' hu,he.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
