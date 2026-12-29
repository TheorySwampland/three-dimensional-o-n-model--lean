module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The radial readers share one moving source and one reference
normalization. Their exterior readings identify the inverse orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info info_mono)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Thermal.Bond (Magnetic Observable probe width)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn from_strong)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active source)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius unit_one flow Backward)
open Stress.Shear.Net.Window (radial)
open Equator.Law (dimension)
open Equator.Rigid (Growth Measured normalized_regular normalizedLaw normalizedKernel)
open Thermal.Infrared hiding Observable
open Thermal.Infrared.Correlation (tick tick_unit)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {s t : Spacing}
    {p : Ultrafilter ℕ} {ρ K M Δ : ℝ} {v w : Magnetic Q}
    {hS : IsRawField S} {hu : ∀ i, 0 < u i} {sc : Scales Q Δ}

theorem Origin.agrees (hν : IsFreeBoundaryState betaChi ν)
    (sc : Scales Q Δ) (hs : s.val ≤ 1)
    (hw : Origin ν hS f hu p t X w) (hv : Origin ν hS f hu p (Dilation.mesh s t) X v)
    {z : Magnetic Q} (hz : AEStronglyMeasurable[info exterior] z Q.toMeasure) :
    ⟪back sc (Dilation.mesh s t) v,action sc (reciprocalScale s) z⟫_ℝ =
      ⟪back sc t w,z⟫_ℝ := by
  refine exterior_induction (m := fun x =>
    ⟪back sc (Dilation.mesh s t) v,action sc (reciprocalScale s) x⟫_ℝ =
    ⟪back sc t w,x⟫_ℝ) hz
    (isClosed_eq (continuous_const.inner (action sc _).continuous)
      (continuous_const.inner continuous_id)) fun Y hY => ?_
  have hr := (resized_cylinder hY Δ (reciprocalScale s)).1
  have h₁ : AEStronglyMeasurable[info exterior]
      (probe Q (resize Δ (reciprocalScale s) Y)) Q.toMeasure := by
    refine (cylinder_probe hr Q).mono (info_mono ?_)
    intro x hx
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      ((one_le_inv₀ s.property).mpr hs) (by norm_num)) hx
  have he : Dilation.mesh (reciprocalScale s) (Dilation.mesh s t) = t :=
    Subtype.ext (inv_mul_cancel_left₀ s.property.ne' _)
  rw [action_probe,back_pair sc _ v h₁,back_pair sc _ w (cylinder_probe hY Q),
    action_probe,action_probe,← resize_mul,he]
  have ho := (resized_cylinder hY Δ t).2
  have ho' : Outside ((Dilation.mesh s t).val/4) (resize Δ t Y) :=
    Outer.outside (div_le_div_of_nonneg_right (mul_le_of_le_one_left t.property.le hs)
      (by norm_num)) ho
  exact tendsto_nhds_unique (hv.pair hν ho') (hw.pair hν ho)

theorem Origin.first (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p unit X w)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v)
    (ho : Germ 1 v) :
    back sc unit w = v := by
  have hm : AEStronglyMeasurable[info exterior] (back sc unit w - v) Q.toMeasure :=
    ((restrict_measurable exterior (action sc (reciprocalScale unit) w)).sub
      (exterior_prediction ho)).congr (Lp.coeFn_sub _ _).symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,sub_eq_zero]
  refine exterior_induction (m := fun x => ⟪back sc unit w,x⟫_ℝ = ⟪v,x⟫_ℝ)
    hm (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) fun Y hY => ?_
  have hs := from_strong hk (Thermal.Bond.strong_read hS f h.pos ν Q Y)
  have hp := hw.pair hν (resized_cylinder hY Δ unit).2
  have he : resize Δ unit Y = Y := resize_one Δ Y
  rw [he] at hp
  rw [back_pair sc unit w (cylinder_probe hY Q),action_probe,he]
  have hh := (resized_cylinder hY Δ unit).2
  rw [he] at hh
  have hh' : Outside ((1:ℝ)/4) Y := hh
  refine tendsto_nhds_unique hp ((hv.inner h.limit.1 hk hs).congr fun i => ?_)
  rw [source,original,real_inner_smul_left,real_inner_smul_left,
    Barrier.orthogonal hν hS f (h.pos i) hh']

variable {x y : space Q Δ}

theorem Reader.flow (hν : IsFreeBoundaryState betaChi ν)
    (hp : Collision.HasProducts (normalizedLaw Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hs : s.val ≤ 1)
    (hx : Reader ν hS f hu p sc t X x)
    (hy : Reader ν hS f hu p sc (Dilation.mesh s t) X y) :
    flow (magneticExtension (normalizedKernel Q)) Δ s.val y = x := by
  obtain ⟨w,hw,hw',_⟩ := hx
  obtain ⟨v,hv,hv',_⟩ := hy
  apply equal_of_reads hg.conformal
  intro a
  obtain ⟨b,hb,hb'⟩ := reflected_flow sc hp hg hs a
  have hi := (reflected_value hp (atom a) Δ).measurable
    (Dual.remote_out (block_inside Q (atom a)) Δ)
  rw [Stress.Insertion.Radial.flow_symm hg.conformal hg.bounded
    (show UnitRadius s.val from ⟨s.property,hs⟩),
    ← hb,← hv' hp b,← hw' hp (atom a),hb']
  exact Origin.agrees hν sc hs hw hv hi

theorem Reader.first (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hp : Collision.HasProducts (normalizedLaw Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hx : Reader ν hS f h.pos p sc unit X x)
    (hy : Realization Q Δ ρ v y)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v) :
    x = y := by
  obtain ⟨w,hw,hx',_⟩ := hx
  have he := hw.first hν hS h hk sc hv hy.wall
  apply equal_of_reads hg.conformal
  intro a
  rw [← hx' hp (atom a),he,hy.represents hp (atom a)]

theorem inverse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i))
    {x : space Q (dimension f Q)} (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v) :
    ∃ Z : ℝ → space Q (dimension f Q),
      Backward (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ Z ∧ Z 1 = x ∧
      ∀ b : ℝ, ∀ hb : UnitRadius b, Reader ν hS f h.pos p sc ⟨b,hb.1⟩ X (Z b) := by
  classical
  have he (b : ℝ) : ∃ z : space Q (dimension f Q), ∀ hb : UnitRadius b,
      Reader ν hS f h.pos p sc ⟨b,hb.1⟩ X z ∧ ‖z‖ ≤ M*(b/8)^(-ρ) := by
    by_cases hb : UnitRadius b
    · obtain ⟨z,hz⟩ := reader (s := ⟨b,hb.1⟩) hν hS hf hw h hk sc hK hM ht hm ha hb.2
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hb hh).elim⟩
  choose Z hZ using he
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := (normalized_regular hν hS hf h.cluster (hg.unit hν hS hf h.cluster)).1.products
  have hgeom := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  refine ⟨Z,⟨?_,M / (8:ℝ)^(-ρ),?_⟩,?_,fun _ hb => (hZ _ hb).1⟩
  · intro a b ha' hb
    exact Reader.flow (s := ⟨a,ha'.1⟩) hν hp hgeom ha'.2
      (hZ b hb).1 (hZ _ (ha'.mul hb)).1
  · intro b hb
    refine (hZ _ hb).2.trans_eq ?_
    rw [Real.div_rpow hb.1.le (by norm_num)]
    ring
  exact Reader.first hν hS h hk hp hgeom (hZ 1 unit_one).1 hx hv

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i))
    {x : space Q (dimension f Q)} (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v) :
    ∃ Z : ℕ → space Q (dimension f Q),
      Wedge.Inverse (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ ρ x tick Z ∧
      ∀ j, Reader ν hS f h.pos p sc (clock j) X (Z j) := by
  obtain ⟨Z,hZ,rfl,hR⟩ := inverse hν hS hf hw h hk sc hK hM ht hm ha hx hv
  obtain ⟨hg,hb,_⟩ := Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster
  exact ⟨_,backward_dyadic hg.conformal hg.bounded (hb ρ) hZ,fun j => hR _ (tick_unit j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable
end
