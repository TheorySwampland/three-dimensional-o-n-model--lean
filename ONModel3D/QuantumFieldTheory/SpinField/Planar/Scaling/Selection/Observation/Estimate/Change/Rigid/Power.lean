module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Scale

/-! # Explicit polynomial price for actual centered magnetic word translations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

open Discrete.Common
open Report.External (extend product variation center)
open Selection.Observation.Estimate.Ward.Detector (marks)
open Mesh.Chain (translation)

variable {I : Type} [Fintype I] {T : Grid.Table I} {z : Spacing → Spacing}
    {b : Spacing} {h a B E w D R G K : ℝ} {ν : Grid.Law} {m : ℕ}
    {x v : Fin m → Point 2} {l : Fin m → Fin 2}
    {u : Set (Point 2)} {A : Stokes.Potential}

variable {L : ℕ}

/-- The cost of the marked translation after removing the external
probe amplitudes. The coefficient has no dependence on the mesh,
the sampling dimensions, the marked sites or their colors. -/
theorem Design.power (ht : Design (extend T z b h x) ν b u (marks I l)
      h a B (center ν z b h x l) D R w E
      (Report.motionPrice a B (center ν z b h x l) m L))
    (hK : 0 < K)
    (ha : ∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K)
    (hV : ∀ j, (extend T z b h x).pos j ∉ u → Stokes.motion A ((extend T z b h x).pos j) = 0)
    (hH : ∀ j k, (extend T z b h x).pos j ∉ u → (extend T z b h x).pos k ∉ u →
      Stokes.cutLine A ((extend T z b h x).pos j) ((extend T z b h x).pos k) = 0)
    (P : Report.Plan (extend T z b h x) (Stokes.motion A) (Stokes.cutLine A) w)
    (hp : ∀ i, Paid ν b h E (P i)) (hd : ∀ i, (P i).Clear (marks I l))
    (hv : ∀ i, Stokes.motion A (x i) = translation (v i)) :
    |(∑ i, ∫ σ, Report.External.variation z b h x l v i σ ∂ν.toMeasure) -
        ∑ i, (P i).value ν (product z b h x l)| ≤
      constant a B m * K * R ^ 6 * D ^ 8 * h⁻¹ ^ (3 + 4*m) *
        (Real.sqrt (Real.sqrt E) + Real.exp (-((L : ℝ) ^ 2) / 4)) := by
  have hg : 0 ≤ Report.motionPrice a B (center ν z b h x l) m L := by
    unfold Report.motionPrice
    positivity
  have hc := center_le ht.bounds ht.rate ht.envelope l
  have he := (ht.centered hg hK ha hV hH P hp hd hv).trans
    (budget_le ht.spacing ht.small ht.size ht.radius hK.le hc)
  have hh := ht.spacing
  refine le_of_mul_le_mul_left (he.trans_eq ?_) (pow_pos (pow_pos hh 4) m)
  rw [pow_add, inv_pow h (4 * m), ← pow_mul]
  have hn := pow_ne_zero (4*m) hh.ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
