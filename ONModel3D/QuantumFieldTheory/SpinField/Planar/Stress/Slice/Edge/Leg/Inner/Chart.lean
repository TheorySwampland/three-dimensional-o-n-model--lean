module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import UniqueCFT.Field.TwoPointGeometry

/-! # One moving-center chart for each face direction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

open Stress.Geometry Matrix

abbrev Space (n : ℕ) := Config 2 n × Point 2

def base : Point 2 := Real.sqrt 2 • faceDirection 0 false

theorem base_ne : base ≠ 0 := smul_ne_zero (by positivity) (faceDirection_ne_zero _ _)

theorem frame_exists (j : Fin 3) (s : Bool) :
    ∃ Q : Tensor, Q.transpose * Q = 1 ∧ Q.mulVec (faceDirection 0 false) = faceDirection j s :=
  UniqueCFT.exists_orthogonal_of_dotProduct_eq _ _
    (by rw [← radius_sq, ← radius_sq, faceDirection_unit, faceDirection_unit])

def frame (j : Fin 3) (s : Bool) : Tensor := (frame_exists j s).choose

theorem frame_orthogonal (j : Fin 3) (s : Bool) :
    (frame j s).transpose * frame j s = 1 := (frame_exists j s).choose_spec.1

theorem frame_base (j : Fin 3) (s : Bool) :
    (frame j s).mulVec base = Real.sqrt 2 • faceDirection j s := by
  rw [base, mulVec_smul]
  exact congrArg (Real.sqrt 2 • ·) (frame_exists j s).choose_spec.2

variable {n : ℕ}

def chart (k : Fin n) (t : Spacing) (j : Fin 3) (s : Bool) (q : Space n) :
    Config 2 (n+1) :=
  Fin.cons (q.1 k + t.val • (frame j s).mulVec q.2) q.1

theorem offset (k : Fin n) (t : Spacing) (j : Fin 3) (s : Bool) (q : Space n) :
    radius (chart k t j s q 0 - chart k t j s q k.succ) = t.val * radius q.2 := by
  simp only [chart, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_left,
    radius_smul t.property.le, radius_mulVec (frame_orthogonal j s)]

def jac (t : Spacing) := ENNReal.ofReal (t.val^3)⁻¹

private theorem center_preserving (t : Spacing) (j : Fin 3) (s : Bool) (p : Point 2) :
    MeasurePreserving (fun v => p + t.val • (frame j s).mulVec v) volume (jac t • volume) := by
  have he : MeasurePreserving (frame j s).mulVec volume volume :=
    NonGaussian.Harmonic.Magnetic.preserving (frame_orthogonal j s)
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hm : MeasurePreserving (fun v : Point 2 => t.val • v) volume (jac t • volume) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [Measure.map_addHaar_smul _ t.property.ne', hd, abs_of_pos
      (inv_pos.mpr (pow_pos t.property 3))]
    rfl
  exact (measurePreserving_add_left (jac t • volume) p).comp (hm.comp he)

theorem chart_preserving (k : Fin n) (t : Spacing) (j : Fin 3) (s : Bool) :
    MeasurePreserving (chart k t j s) volume (jac t • volume) := by
  have hQ := (center_preserving t j s)
  have hm : MeasurePreserving (fun q : Space n =>
      (q.1, q.1 k + t.val • (frame j s).mulVec q.2)) volume
      ((volume : Measure (Config 2 n)).prod (jac t • volume)) := by
    refine (MeasurePreserving.id (volume : Measure (Config 2 n))).skew_product
      (g := fun (y : Config 2 n) (v : Point 2) => y k + t.val • (frame j s).mulVec v) ?_
      (ae_of_all _ fun y => (hQ (y k)).map_eq)
    have hv : Measurable (frame j s).mulVec :=
      (NonGaussian.Harmonic.Magnetic.preserving (frame_orthogonal j s)).measurable
    exact ((measurable_pi_apply k).comp measurable_fst).add
      ((hv.comp measurable_snd).const_smul t.val)
  have hs := Measure.measurePreserving_swap.comp hm
  rw [Measure.prod_smul_left] at hs
  let u := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  have hu : MeasurePreserving u volume volume :=
    (volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0).symm
  have hu' : MeasurePreserving u (jac t • volume) (jac t • volume) := by
    refine ⟨hu.measurable, ?_⟩
    rw [Measure.map_smul _ hu.measurable.aemeasurable, hu.map_eq]
  simpa only [u, Function.comp_def, Prod.swap_prod_mk,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero'] using! hu'.comp hs


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
