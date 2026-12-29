module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Level
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from a narrowing spherical shell to its full magnetic
record. The dilations act inversely on the test windows and on
the radii of their corresponding observation regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection

open Critical Filter MeasureTheory
open Equator.Rigid (normalizedLaw)
open NonGaussian (betaChi)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Separation.Boundary (Markov ProjectionLimit)
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Recovery.Strong.Magnetic (evaluate)
open Thermal.Bond.Single (field preserves reciprocalScale field_mul)
open Critical.Interaction (radius)

private theorem field_info (Δ : ℝ) (r : Spacing) {U V : Set (Point 2)}
    (hu : ∀ x, r.val⁻¹ • x ∈ U → x ∈ V) :
    @Measurable (Field 2) (Field 2) (info V) (info U) (field Δ r) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  refine Measurable.of_eval fun f => ?_
  let e := (Dilation.space (reciprocalScale r)).toHomeomorph
  have hc : HasCompactSupport ⇑(Dilation.pull (reciprocalScale r) f.val) :=
    f.property.1.comp_homeomorph e
  have hs : tsupport ⇑(Dilation.pull (reciprocalScale r) f.val) ⊆ V :=
    fun x hx => hu x (f.property.2 (tsupport_comp_subset_preimage ⇑f.val e.continuous hx))
  exact measurable_const.mul (evaluate hc hs)

private theorem field_cancel (Δ : ℝ) (r : Spacing) (ω : Field 2) :
    field Δ (reciprocalScale r) (field Δ r ω) = ω := by
  have he : Dilation.mesh (reciprocalScale r) r = ⟨1,one_pos⟩ :=
    Subtype.ext (inv_mul_cancel₀ r.property.ne')
  rw [← field_mul,he]
  apply ContinuousLinearMap.ext
  intro f
  change (1:ℝ) ^ (Δ-3) * ω (Dilation.pull (reciprocalScale ⟨1,one_pos⟩) f) = ω f
  rw [Real.one_rpow,one_mul]
  refine congrArg ω (SchwartzMap.ext fun x => ?_)
  change f ((1:ℝ)⁻¹ • x) = _
  rw [inv_one,one_smul]

theorem dilated (s : Radial.System Q Δ)
    {U : Set (Point 2)} {D : ℕ → Set (Point 2)}
    {a : ℕ → Spacing} (ha : Tendsto (fun n => (a n).val) atTop (𝓝 1))
    (hd : ∀ n y, y ∈ D n ↔ (a n).val⁻¹ • y ∈ U) :
    ProjectionLimit (normalizedLaw Q).toMeasure (fun n => info (D n)) (info U) := by
  refine transport (info_le _) (fun _ => info_le _)
    (fun n => preserves (scales s) (a n))
    (fun n => preserves (scales s) (reciprocalScale (a n)))
    (fun n => field_cancel Δ (a n)) (fun n => field_info _ _ fun y => (hd n y).mpr)
    ?_ (strong_scale s ha)
  intro n
  refine field_info _ _ fun y hy => ?_
  have h := (hd n _).mp hy
  change (a n).val⁻¹ • (a n).val⁻¹⁻¹ • y ∈ U at h
  rwa [inv_inv,inv_smul_smul₀ (a n).property.ne'] at h

theorem sphere (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Markov (normalizedLaw Q).toMeasure (info (upper radius 1)) (info (lower radius 1))
      (record radius 1 (fun n => 1/((n:ℝ)+2))) := by
  let d := fun n : ℕ => 1/((n:ℝ)+2)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hm : Antitone d := fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)
  have ht : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let r : ℕ → Spacing := fun n => ⟨1+d n,add_pos one_pos (hd n)⟩
  let a : ℕ → Spacing := fun n => ⟨1-d n,sub_pos.mpr (by
    unfold d
    exact (div_lt_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n]))⟩
  have hr : Tendsto (fun n => (r n).val) atTop (𝓝 1) := by
    simpa only [add_zero] using ht.const_add 1
  have ha : Tendsto (fun n => (a n).val) atTop (𝓝 1) := by
    simpa only [sub_zero] using ht.const_sub 1
  refine level s hν hS hp hQ Collision.radius_continuous 1 hd hm
    (dilated s hr ?_) (dilated s ha ?_) (dilated s ha ?_) (dilated s hr ?_)
  all_goals
    intro n y
    simp only [upper,lower,Set.mem_ofPred_eq,Stress.Geometry.interaction_radius]
  · rw [Stress.Geometry.radius_smul (inv_pos.mpr (r n).property).le,← div_eq_inv_mul,
      lt_div_iff₀ (r n).property,one_mul]
  · rw [Stress.Geometry.radius_smul (inv_pos.mpr (a n).property).le,← div_eq_inv_mul,
      div_lt_iff₀ (a n).property,one_mul]
  · rw [Stress.Geometry.radius_smul (inv_pos.mpr (a n).property).le,← div_eq_inv_mul,
      lt_div_iff₀ (a n).property,one_mul]
  rw [Stress.Geometry.radius_smul (inv_pos.mpr (r n).property).le,← div_eq_inv_mul,
    div_lt_iff₀ (r n).property,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection
end
