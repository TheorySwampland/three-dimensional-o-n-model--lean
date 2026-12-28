module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Measurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! The three exact scalar pairings on the annulus are separately
integrable against a continuous cutoff. Bounds for the moving ends
use ordinary fourth moments after the fixed change of sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {x y : Point 2} {r : Spacing}

open Insertion.Radial (Space BoundedOrbit Band)

namespace Table

variable {A : Table ι} {B : Table κ} {C : Table τ}
    {v : Space (magneticExtension K) Δ}

variable {α : Point 2 → ℝ}

theorem slice_integrable (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (v : Space (magneticExtension K) Δ) :
    Integrable (fun x => α x * slice (magneticExtension K) Δ r A B v x) := by
  refine ring_integrable (M := ‖v‖ * ((r.val ^ (-3:ℝ) * normFour μ A) *
    (r.val ^ (-3:ℝ) * normFour μ B))) hα hs ?_ ?_
  · have hm := moving_pair hl.conformal A (B.approx Δ r 0) r
      (show Measurable (fun x : ringRegion => (x : Point 2)) from measurable_subtypeVal)
    exact (StronglyMeasurable.inner (𝕜 := ℝ) (stronglyMeasurable_const (b := v)) hm).measurable
  · intro x hx
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (inner_pair_norm hl ha hb (ringRegion_valid ha hb Δ hr hx))
        (norm_nonneg _))

private theorem finite_integrable_of (hl : MagneticLaw μ K Δ) (hb : B.valid) (hd : C.valid)
    (hr : r.val ≤ 1/32) (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (v : Space (magneticExtension K) Δ) (u : Point 2 → Point 2) (hu : Measurable u)
    (ho : Set.MapsTo u ringRegion ringRegion) :
    Integrable (fun x => α x * finite (magneticExtension K) Δ r v B C (u x) 0) := by
  refine ring_integrable (M := ((r.val ^ (-3:ℝ) * normFour μ B) *
    (r.val ^ (-3:ℝ) * normFour μ C)) * ‖enlarge.val ^ (3:ℝ) • v‖) hα hs ?_ ?_
  · let D := (B.approx Δ r 0).join ((C.approx Δ r 0).invert Δ)
    let η := fun x : ringRegion => -(enlarge.val • u x)
    have he : Measurable η := ((show Measurable (fun _ : ringRegion => enlarge.val) from
      measurable_const).smul (hu.comp measurable_subtypeVal)).neg
    have hg (x : ringRegion) : (D.place Δ enlarge (η x)).good :=
      (hb.outer hd Δ hr (ringRegion_separated (ho x.property))).exterior_good
    have hm := moving_exterior hl.conformal D enlarge he hg
    exact (StronglyMeasurable.inner (𝕜 := ℝ) hm
      (stronglyMeasurable_const (b := enlarge.val ^ (3:ℝ) • v))).measurable
  · intro x hx
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (outer_pair_norm hl hb hd hr
        (ringRegion_separated (ho hx))) (norm_nonneg _))

theorem finite_integrable (hl : MagneticLaw μ K Δ) (hb : B.valid) (hd : C.valid)
    (hr : r.val ≤ 1/32) (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (v : Space (magneticExtension K) Δ) :
    Integrable (fun x => α x * finite (magneticExtension K) Δ r v B C x 0) :=
  finite_integrable_of hl hb hd hr hα hs v id measurable_id (fun _ hx => hx)

theorem finite_neg_integrable (hl : MagneticLaw μ K Δ) (hb : B.valid) (hd : C.valid)
    (hr : r.val ≤ 1/32) (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (v : Space (magneticExtension K) Δ) :
    Integrable (fun x => α x * finite (magneticExtension K) Δ r v B C (-x) 0) :=
  finite_integrable_of hl hb hd hr hα hs v Neg.neg measurable_neg
    (fun _ hx => ringRegion_neg hx)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
