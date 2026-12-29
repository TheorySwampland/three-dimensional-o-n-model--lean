module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! Inverse dilation of a physical reading. The contraction is for the
actual inner cube. An exterior cylinder is transported with the same
finite list of readings and the full volume normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Thermal.Bond (Magnetic probe)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (Window info evaluate)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open scoped InnerProductSpace Topology BoundedContinuousFunction Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {F : Thermal.Bond.Test}

private theorem inverse_field (Δ : ℝ) (s : Spacing) (ω : Field 2) :
    field Δ s (field Δ (reciprocalScale s) ω) = ω := by
  rw [← field_mul,show Dilation.mesh s (reciprocalScale s) = ⟨1,one_pos⟩ from
    Subtype.ext (mul_inv_cancel₀ s.property.ne')]
  apply ContinuousLinearMap.ext
  intro g
  change (1:ℝ) ^ (Δ-3) * ω (Dilation.pull (reciprocalScale ⟨1,one_pos⟩) g) = ω g
  rw [Real.one_rpow,one_mul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change g ((1:ℝ)⁻¹ • x) = g x
  rw [inv_one,one_smul]

theorem undo (hs : Scales Q Δ) (s : Spacing) (v : Magnetic Q) :
    action hs (reciprocalScale s) (action hs s v) = v := by
  have ht := Thermal.Bond.Single.preserves hs (reciprocalScale s)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (action hs s v) ht).trans ?_
  refine (ht.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving v (Thermal.Bond.Single.preserves hs s))).trans ?_
  exact Eventually.of_forall fun ω => congrArg v (inverse_field Δ s ω)

private theorem cube_observation (s : Spacing) (Δ : ℝ) :
    @Measurable (Field 2) (Field 2) (info (Dual.cube unit)) (info (Dual.cube s))
      (field Δ (reciprocalScale s)) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (Dual.cube unit)
  refine Measurable.of_eval fun g => ?_
  let t := reciprocalScale (reciprocalScale s)
  let k := Dilation.pull t g.val
  let e := (Dilation.space t).toHomeomorph
  have hc : HasCompactSupport ⇑k := g.property.1.comp_homeomorph e
  have hk : tsupport ⇑k ⊆ Dual.cube unit := by
    intro x hx
    have hu := g.property.2 (tsupport_comp_subset_preimage ⇑g.val e.continuous hx)
    change s.val⁻¹⁻¹ • x ∈ Metric.ball (0 : Point 2) (s.val/8/2) at hu
    rw [Metric.mem_ball,dist_zero_right,inv_inv,norm_smul,Real.norm_of_nonneg s.property.le] at hu
    rw [Dual.cube,Metric.mem_ball,dist_zero_right]
    change ‖x‖ < (1:ℝ)/8/2
    exact (mul_lt_mul_iff_right₀ s.property).mp (by
      rw [← mul_div_assoc,← mul_div_assoc,mul_one]
      exact hu)
  exact measurable_const.mul (evaluate hc hk)

private theorem cube_move (hs : Scales Q Δ) (s : Spacing) {v : Magnetic Q}
    (hv : AEStronglyMeasurable[info (Dual.cube s)] v Q.toMeasure) :
    AEStronglyMeasurable[info (Dual.cube unit)]
      (action hs (reciprocalScale s) v) Q.toMeasure := by
  let t := reciprocalScale s
  have ht := Thermal.Bond.Single.preserves hs t
  refine ⟨hv.mk v ∘ field Δ t,hv.stronglyMeasurable_mk.comp_measurable
    (cube_observation s Δ),?_⟩
  exact (Lp.coeFn_compMeasurePreserving v ht).trans
    (ht.quasiMeasurePreserving.ae_eq_comp hv.ae_eq_mk)

theorem cube_contract (hs : Scales Q Δ) (s : Spacing) (F : Thermal.Bond.Test) :
    ‖restrict (Dual.cube s) (probe Q (resize Δ s F))‖ ≤
      ‖restrict (Dual.cube unit) (probe Q F)‖ := by
  let v := probe Q F
  let x := action hs s v
  let y := restrict (Dual.cube s) x
  let z := action hs (reciprocalScale s) y
  have hz := cube_move hs s (restrict_measurable (Dual.cube s) x)
  have hi : ⟪restrict (Dual.cube unit) v,z⟫_ℝ = ‖y‖^2 := by
    have h := undo hs s v
    rw [Dual.left hz,← h]
    change ⟪action hs (reciprocalScale s) x,action hs (reciprocalScale s) y⟫_ℝ = _
    rw [LinearIsometry.inner_map_map,← Dual.left (restrict_measurable (Dual.cube s) x),
      real_inner_self_eq_norm_sq]
  have he := real_inner_le_norm (restrict (Dual.cube unit) v) z
  rw [hi,show ‖z‖ = ‖y‖ from LinearIsometry.norm_map _ _,sq] at he
  rw [← action_probe hs]
  rcases (norm_nonneg y).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_right he h

private noncomputable def outerTest (s : Spacing) (g : Window exterior) :
    Window {x | s.val/4 < radius x} := by
  let e := (Dilation.space (reciprocalScale s)).toHomeomorph
  refine ⟨Dilation.pull (reciprocalScale s) g.val,g.property.1.comp_homeomorph e,?_⟩
  intro x hx
  have hu := g.property.2 (tsupport_comp_subset_preimage ⇑g.val e.continuous hx)
  change 1/4 < radius (s.val⁻¹ • x) at hu
  have hr : radius (s.val⁻¹ • x) = s.val⁻¹ * radius x :=
    Stress.Geometry.radius_smul (inv_pos.mpr s.property).le x
  rw [hr,← div_eq_inv_mul,
    lt_div_iff₀ s.property] at hu
  change s.val/4 < radius x
  linarith only [hu]

private theorem outer_cylinder (h : Cylinder exterior F) (Δ : ℝ) (s : Spacing) :
    Cylinder {x | s.val/4 < radius x} (resize Δ s F) := by
  obtain ⟨T,P,hP⟩ := h
  let U := T.image (outerTest s)
  let k : ↥T → ↥U := fun i => ⟨outerTest s i.val,Finset.mem_image_of_mem _ i.property⟩
  let ψ : (↥U → ℝ) → (↥T → ℝ) := fun w i => s.val ^ (Δ-3) * w (k i)
  have ht : Continuous ψ := continuous_pi fun i => continuous_const.mul (continuous_apply (k i))
  refine ⟨U,P.compContinuous ⟨ψ,ht⟩,?_⟩
  funext ω
  refine (congrFun hP (field Δ s ω)).trans ?_
  refine congrArg P (funext fun i => ?_)
  change s.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale s) i.val.val) =
    s.val ^ (Δ-3) * ω ((outerTest s i.val).val)
  rfl

theorem resized_cylinder (hs : Cylinder exterior F) (Δ : ℝ) (s : Spacing) :
    Cylinder {x | s.val/4 < radius x} (resize Δ s F) ∧ Outside (s.val/4) (resize Δ s F) := by
  have ht := outer_cylinder hs Δ s
  refine ⟨ht,?_⟩
  obtain ⟨T,P,hP⟩ := ht
  intro ω η he
  rw [hP]
  refine congrArg P (funext fun i => ?_)
  apply he i.val.val
  intro x hx
  by_contra hn
  exact hx.not_gt (i.val.property.2 (subset_tsupport _ hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
