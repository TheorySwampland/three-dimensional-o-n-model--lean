module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Curve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Derivative
import Mathlib.Analysis.Complex.RealDeriv

/-! A unit-time tensor packet determines the divergence at time
two by differentiating a translated magnetic test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

open Metric (ball ball_mem_nhds)

private theorem derivative_read (B : Reflection Q) (X : B.Space) (p : Probe) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => ⟪X,curve B i (1/2) s (B.vector p)⟫_ℂ)
      ⟪differential B i (1/2) X,B.vector p⟫_ℂ 0 := by
  have hd := (curve_diff B i).differentiableAt
    (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/2))
  have he := hd.hasDerivAt.clm_apply (hasDerivAt_const (0:ℂ) (B.vector p))
  rw [map_zero,add_zero] at he
  have hu := (innerSL ℂ X).hasFDerivAt.comp_hasDerivAt (0:ℂ) he
  rw [differential,ContinuousLinearMap.adjoint_inner_left]
  refine HasDerivAt.comp_ofReal (e := fun z => ⟪X,curve B i (1/2) z (B.vector p)⟫_ℂ) ?_
  rw [Complex.ofReal_zero]
  exact hu

theorem differential_read (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (hd : RegularAtProbes F) {X : B.Space} (i : Fin 3)
    (he : ∀ p, ⟪X,B.vector p⟫_ℂ = reading F i 0 1 p) (p : Probe) :
    ⟪differential B i (1/2) X,B.vector p⟫_ℂ = derivative F i 0 i 2 p := by
  have h₁ := Stress.Insertion.Radial.through (hd p i 0 _ (p.separated two_pos)) (-Rotation.axis i)
  have h₂ : HasDerivAt (displaced F i 0 i 2 p) (derivative F i 0 i 2 p) 0 := by
    unfold displaced derivative
    simpa only [smul_neg,sub_eq_add_neg,map_neg] using h₁.ofReal_comp
  refine (derivative_read B X p i).unique (h₂.congr_of_eventuallyEq ?_)
  have hδ : (0:ℝ) < 2/4 := by norm_num
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with s hs'
  have ha := abs_lt.mpr hs'
  rw [show (1/2:ℝ) = 2/4 by norm_num,curve,cut_move B p i ha,he]
  have htr := hs i 0 p.label p.position _ (offset_separate p i two_pos ha) (offset i (2/4) s)
  rw [offset_add,show (2/2:ℝ) = 1 by norm_num] at htr
  exact congrArg Complex.ofReal htr

theorem vector_eq (h : Bounds B F D)
    (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (hd : RegularAtProbes F) (X : Fin 3 → B.Space)
    (he : ∀ i p, ⟪X i,B.vector p⟫_ℂ = reading F i 0 1 p)
    (hm : ∑ i, differential B i (1/2) (X i) ∈ B.span) :
    h.vector 2 = ∑ i, differential B i (1/2) (X i) := by
  refine Bounded.ext (v := B.vector) (h.property two_pos).1 hm fun p => ?_
  rw [(h.property two_pos).2.2,sum_inner]
  simp only [differential_read hs hd _ (he _) p,divergence,derivative,← Complex.ofReal_sum,
    Finset.sum_neg_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
