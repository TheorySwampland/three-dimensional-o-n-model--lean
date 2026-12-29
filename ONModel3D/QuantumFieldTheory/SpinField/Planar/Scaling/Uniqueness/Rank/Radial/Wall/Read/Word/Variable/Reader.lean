module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reader
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The weak wall reading, scaled back to the unit sphere, has an
equal-norm radial representative for a variable lattice observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Thermal.Bond (Magnetic Observable Vector width probe)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Equator.Law (dimension)
open Equator.Rigid (Growth Measured normalized_regular normalizedLaw)
open Stress.Multiple.Expansion.Window
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {s : Spacing}
    {p : Ultrafilter ℕ} {ρ K M Δ : ℝ} {w : Magnetic Q}

theorem Origin.box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hw : Origin ν hS f h.pos p s X w) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop) (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1)
    {U : Set (QFTInfra.Foundation.Point 2)} {F : Thermal.Bond.Test} (hF : Cylinder U F) :
    |⟪w,probe Q F⟫_ℝ| ≤ M*(s.val/8)^(-ρ) * ‖restrict (Dual.cube s) (probe Q F)‖ := by
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  have hl := Dual.box_limit hν hS (vanishing_reciprocal h.strict h.pos)
    h.limit.1 (cluster_competes hν hS hf h.cluster).1
    (Separation.Transfer.rectangular 0 (half_pos hp)) hF
  refine le_of_tendsto_of_tendsto (hw F).abs
    ((hl.mono_left hk).const_mul (M*(s.val/8)^(-ρ))) ?_
  filter_upwards [ha,Dual.Variable.room hm ht hp,wall_bound hK hM ht hm ha hs] with i hi hr hb
  have hr' : 1 ≤ (r i:ℝ) := by exact_mod_cast hr.1
  have hg : 2 ≤ width (s.val/8) (u i) := by linarith only [hr',hr.2]
  let a := reciprocal (u i) (h.pos i)
  let A := location a ⁻¹' Dual.cube s
  let Z := Thermal.Bond.read ν hS f a F
  have he : ⟪innerWall ν s (u i) (X i),Z⟫_ℝ =
      ⟪innerWall ν s (u i) (X i),Dual.boxPrediction A Z⟫_ℝ := by
    rw [innerWall,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm,real_inner_comm (Dual.boxPrediction A Z)]
    exact congrArg (_ * ·) (inner_condExpL2_eq_inner_fun (Cell.information_le A) Z _
      (Dual.Variable.wall_box ν (h.pos i) hg hi.localize hr.2)).symm
  change |⟪innerWall ν s (u i) (X i),Z⟫_ℝ| ≤ _
  rw [he]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem Origin.inside (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p s X w)
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1) :
    AEStronglyMeasurable[info interior] (back sc s w) Q.toMeasure := by
  let B := M*(s.val/8)^(-ρ)
  refine Dual.shared (s := unit) (B := B) hν hS hf h sc
    (restrict_measurable _ _) le_rfl fun y hy => ?_
  let E := {z : Magnetic Q | |⟪back sc s w,z⟫_ℝ| ≤ B * ‖restrict (Dual.cube unit) z‖}
  have hc : Continuous (fun z : Magnetic Q => restrict (Dual.cube unit) z) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le (Dual.cube unit))).continuous
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id).abs
    (continuous_const.mul hc.norm)
  suffices y ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY,hh⟩ := Wall.approximate hy hε
  refine ⟨probe Q Y,?_,hh⟩
  change |⟪back sc s w,probe Q Y⟫_ℝ| ≤ _
  rw [back_pair sc s w (cylinder_probe hY Q),action_probe]
  exact (hw.box hν hS hf h hk hK hM ht hm ha hs (resized_cylinder hY Δ s).1).trans
    (mul_le_mul_of_nonneg_left (cube_contract sc s Y)
      (mul_nonneg hM.le (Real.rpow_nonneg (div_nonneg s.property.le (by norm_num)) _)))

def Reader (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (sc : Scales Q Δ)
    (s : Spacing) (X : ℕ → Observable) (x : space Q Δ) : Prop :=
  ∃ w : Magnetic Q, Origin ν hS f hu p s X w ∧
    (∀ hm : Collision.HasProducts (normalizedLaw Q), Read.Represents Q Δ (back sc s w) x hm) ∧
    ‖x‖ = ‖back sc s w‖

theorem reader (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1) :
    ∃ x : space Q (dimension f Q), Reader ν hS f h.pos p sc s X x ∧
      ‖x‖ ≤ M*(s.val/8)^(-ρ) := by
  obtain ⟨w,hn,ho⟩ := origin hS h hk hK hM ht hm ha hs
  have hi := ho.inside hν hS hf h hk sc hK hM ht hm ha hs
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hf h.cluster
  have hpos : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hreg := (normalized_regular hν hS hf h.cluster hu).1
  have hh := hg.normalized_moments hν hS hf h.cluster sc
  have hc := conformal hν hS hf hw h.cluster
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  have hgeom := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  obtain ⟨V,hV,hV'⟩ := represent hpos hreg hh hc hp hgeom hi (restrict_measurable _ _)
  exact ⟨V,⟨w,ho,fun _ => hV,hV'⟩,hV'.trans_le ((back_norm sc s w).trans hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable
end
