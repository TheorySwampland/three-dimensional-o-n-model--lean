module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Cut

/-! Replace the distant leg by the physical orbit at each fixed
exterior distance. No limit of the near magnetic wave is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Topology InnerProductSpace
open Wall (Observable Pair)
open Delete.Exterior (PointField planeSignal time_order radius_limit)
open Selection.Threshold (Fiber)
open Axial (shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {K : Family N Axial.width}
  {P : Fiber} {A : Frame P l} {ξ : ℝ → P.E} {d t y : ℝ} {F : ι → Observable}
  {Q : ℝ × ℕ × ι → Pair}

def reading (A : Frame P l) (ξ : ℝ → P.E) (K : Family N Axial.width)
    (d t : ℝ) (F : ι → Observable) (y : ℝ) (z : ℕ × ι) :=
  y^(2*d) * ⟪vector K d t F z,A.lift z.2 (ξ (y-t))⟫_ℝ

theorem replace (hk : PointField A ξ d K) (hn : Tendsto N l atTop) (ht : 0 < t)
    (hf : Test l N t F) (hx : Represents l atTop Axial.width d (sample K) Q)
    (hy : Delete.Exterior.Represents l atTop (shifted N K d) d Q) :
    ∀ᶠ y : ℝ in atTop, Tendsto
      (fun z => value F Q y z - reading A ξ K d t F y z) (atTop.curry l) (𝓝 0) := by
  filter_upwards [eventually_curry_iff.mp hx,eventually_curry_iff.mp hy,eventually_gt_atTop t]
    with y hX hY hyt
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  obtain ⟨hp,hq⟩ := time_order hn (radius_limit hn ht) (radius_limit hn (ht.trans hyt)) hyt
  have hu := ((hk _ (sub_pos.mpr hyt) _ hq).const_mul (‖ξ t‖+1)).const_mul |y^(2*d)|
  rw [mul_zero,mul_zero] at hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hu)
  filter_upwards [hX,hY,support d K hn ht,hs.eventually hp,hs.eventually hf,
    bound hk hn ht hf] with z hx hy hz hp hf hb
  rw [sub_zero,split hf hz.1 hz.2 hp hx hy,reading,← mul_sub,Real.norm_eq_abs,
    abs_mul,← inner_sub_right,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
