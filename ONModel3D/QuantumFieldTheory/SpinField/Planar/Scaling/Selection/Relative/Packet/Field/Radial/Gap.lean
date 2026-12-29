module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Compact
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A strict radial gap gives an arbitrarily small Hilbert
contribution plus a first-moment cost at the outer end. Only the
actual field L² norm is used on the inner side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (flow)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (x : Point 2) {r R t : Spacing}

theorem gap (hr : r.val = R.val * t.val) (ht : t.val < 1) (ε : ℝ) (he : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ P ∈ interior Q x r, ∀ F ∈ exterior s x R,
      |⟪P,F⟫| ≤ ε * ‖F‖ * ‖P‖ + C * (∫ ω, |F ω| ∂(normalizedLaw Q).toMeasure) * ‖P‖ := by
  have : CompleteSpace (exterior s x R) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let B := outward s x R
  let E := (exterior s x R).subtypeL.comp (ContinuousLinearMap.adjoint B)
  let T := E.comp (flow (magneticExtension (normalizedKernel Q)) Δ t.val)
  have hc : IsCompactOperator T := (s.compact _ ⟨t.property,ht⟩).clm_comp E
  obtain ⟨C,hC,h⟩ := compact_pair hc ε he
  refine ⟨C,hC,fun P hP F hF => ?_⟩
  let p : interior Q x r := ⟨P,hP⟩
  let f : exterior s x R := ⟨F,hF⟩
  let v := inward s x r p
  have hv : ‖v‖ ≤ ‖P‖ := inward_norm s x r p
  have hi : ⟪P,F⟫ = ⟪F,T v⟫ := by
    refine (crossed s x hr ht.le p f).trans ?_
    rw [real_inner_comm]
    exact (ContinuousLinearMap.adjoint_inner_right B f _).symm
  rw [hi]
  exact (h F v).trans (add_le_add
    (mul_le_mul_of_nonneg_left hv (mul_nonneg he.le (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left hv (mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
