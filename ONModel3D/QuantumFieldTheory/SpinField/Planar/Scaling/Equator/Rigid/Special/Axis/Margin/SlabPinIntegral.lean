module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPinSpatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabIntegralGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Spatial smearing controls the pair integral even when either time argument is pinned. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Critical.Interaction Collision MeasureTheory NonGaussian QFTInfra.Foundation Set
open Critical.Rotation (Plane)
open scoped ContDiff

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {q : ℝ} {f g : Plane → ℝ}

private theorem pinPoint_event_symm (b : Bool) (t : ℝ) (y : Plane) :
    pinPoint b (Reading.event.symm (t,y)) = Reading.event.symm (pinTime b t,y) := by
  simp only [pinPoint, Reading.event.apply_symm_apply]

theorem slab_pin_integrable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hq : 0 < q) (h2 : q < 2)
    (hy : 0 < line Q 1) (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (b c : Bool) (n m : ℕ) :
    Integrable (fun x : Point 2 × Point 2 =>
      Magnetic.kernel Q 2 ![0,0] ![pinPoint b x.1,pinPoint c x.2] *
        slabTest n hf hfc x.1 * slabTest m hg hgc x.2) := by
  classical
  let F := slabTest n hf hfc
  let G := slabTest m hg hgc
  let space₁ (x : Point 2 × Point 2) := (Reading.event x.1).2
  let space₂ (x : Point 2 × Point 2) := (Reading.event x.2).2
  let d (x : Point 2 × Point 2) := ‖space₁ x - space₂ x‖
  let r (x : Point 2 × Point 2) := radius (pinPoint b x.1 - pinPoint c x.2)
  let K (x : Point 2 × Point 2) := Magnetic.kernel Q 2 ![0,0] ![pinPoint b x.1,pinPoint c x.2]
  let U : Set (Point 2 × Point 2) := {x | space₁ x ≠ space₂ x}
  have hU : IsOpen U := isOpen_ne_fun
    (continuous_snd.comp (Reading.event.continuous.comp continuous_fst))
    (continuous_snd.comp (Reading.event.continuous.comp continuous_snd))
  have hrad : Continuous r := Collision.radius_continuous.comp
    (((continuous_pinPoint b).comp continuous_fst).sub ((continuous_pinPoint c).comp continuous_snd))
  have hle (x : Point 2 × Point 2) : d x ≤ r x :=
    Transfer.norm_sub_le_event_radius _ _ _ _
  have hsep {x : Point 2 × Point 2} (hx : x ∈ U) : pinPoint b x.1 ≠ pinPoint c x.2 := by
    intro he
    apply hx
    simpa only [event_pinPoint] using congrArg (fun y : Point 2 => (Reading.event y).2) he
  have hpos {x : Point 2 × Point 2} (hx : x ∈ U) : 0 < d x :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hline : ContinuousOn (fun x => line Q (r x)) U :=
    (continuous_line hν hS hp hQ).comp hrad.continuousOn fun x hx =>
      (hpos hx).trans_le (hle x)
  have hk (x : Point 2 × Point 2) (hx : x ∈ U) : K x = line Q (r x) :=
    Rigid.radial hν hS hp hQ (hsep hx)
  have hkm : AEStronglyMeasurable K volume := by
    refine (hline.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      hU.measurableSet).aestronglyMeasurable.congr ?_
    filter_upwards [slab_spatial_ae_ne] with x hx
    simpa only [Set.piecewise, ite_eq_left (show x ∈ U from hx)] using (hk x hx).symm
  let w (x : Point 2 × Point 2) := |F x.1| * |G x.2|
  have hw : Continuous w := (F.continuous.comp continuous_fst).abs.mul
    (G.continuous.comp continuous_snd).abs
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((slabTest_compact n hf hfc).prod (slabTest_compact m hg hgc)) ?_
    intro x hx
    change |F x.1| * |G x.2| ≠ 0 at hx
    exact ⟨subset_tsupport _ (abs_ne_zero.mp (left_ne_zero_of_mul hx)),
      subset_tsupport _ (abs_ne_zero.mp (right_ne_zero_of_mul hx))⟩
  have hi : Integrable (fun x => line Q 1 * (d x ^ (-q) * w x)) := by
    have h := (slab_spatial_weight_locallyIntegrable h2).integrable_smul_left_of_hasCompactSupport hw hwc
    simpa only [d, space₁, space₂, smul_eq_mul, mul_comm (w _)] using h.const_mul (line Q 1)
  refine hi.mono' ((hkm.mul (F.continuous.comp continuous_fst).aestronglyMeasurable).mul
    (G.continuous.comp continuous_snd).aestronglyMeasurable) ?_
  filter_upwards [slab_spatial_ae_ne] with x hx
  have hr := (hpos hx).trans_le (hle x)
  have hd := Real.rpow_le_rpow_of_nonpos (hpos hx) (hle x) (neg_nonpos.mpr hq.le)
  have hnon := (line_order hν hS hp hQ hr le_rfl).1
  change ‖K x * F x.1 * G x.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, hk x hx, abs_of_nonneg hnon]
  calc
    _ ≤ (line Q 1 * d x ^ (-q)) * |F x.1| * |G x.2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hmajor _ hr).trans (mul_le_mul_of_nonneg_left hd hy.le)) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by dsimp only [w]; ring

theorem slab_pin_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hq : 0 < q) (h2 : q < 2)
    (hy : 0 < line Q 1) (hmajor : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (b c : Bool) (n m : ℕ) :
    (∫ x : Point 2 × Point 2, Magnetic.kernel Q 2 ![0,0] ![pinPoint b x.1,pinPoint c x.2] *
      slabTest n hf hfc x.1 * slabTest m hg hgc x.2) =
    ∫ p : ℝ × ℝ, slabTime n p.1 * slabTime m p.2 *
      Transfer.planePair Q f g (pinTime c p.2 - pinTime b p.1) := by
  let K (x y : Point 2) := Magnetic.kernel Q 2 ![0,0] ![pinPoint b x,pinPoint c y]
  have hi := slab_pin_integrable hν hS hp hQ hq h2 hy hmajor hf hfc hg hgc b c n m
  obtain ⟨hj,he⟩ := slab_integral_group K hf hfc hg hgc n m 0
    (by simpa only [K, Pi.single_zero, sub_zero] using hi)
  simp only [K, Pi.single_zero, sub_zero, pinPoint_event_symm] at hj he
  rw [he, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hj
  rw [integral_prod _ hj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  have hi' := Transfer.planePair_integrable hν hS hp hQ hq h2 hy hmajor
    hf.continuous hg.continuous hfc hgc (pinTime b p.1) (pinTime c p.2)
  rw [integral_const_mul_of_integrable hi', Transfer.planePair_translate hν hS hp hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
