module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates
import Mathlib.Tactic.Positivity

/-! Select fixed coordinate preimages using surjectivity on the full low space. The projection is performed after taking a linear section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
set_option maxRecDepth 4096
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

def Commutes (T : (κ → ℝ) →L[ℝ] L) :=
  ∀ g x, T (rotate sp e g x) = turn g (T x)

theorem projection_of_fixed {T : (κ → ℝ) →L[ℝ] L} (h : Commutes sp e T) (x : κ → ℝ)
    (hx : (T x).val ∈ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed sp.system sp.orthogonal) : T (project sp e x) = T x := by
  rw [project_apply,map_smul,map_sum]
  have he (g : Group3) : T (rotate sp e g x) = T x := (h g x).trans (Subtype.ext (hx g))
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card Group3:ℝ) ≠ 0 by positivity),one_smul]

theorem preimage [FiniteDimensional ℝ L] {T : (κ → ℝ) →L[ℝ] L}
    (h : Commutes sp e T) (ht : Function.Surjective T) :
    ∃ R : Z →L[ℝ] κ → ℝ, (∀ y, T (R y) = includeBand sp y) ∧
      ∀ g y, rotate sp e g (R y) = R y := by
  obtain ⟨S,hS⟩ := T.exists_rightInverse_of_surjective (T.range_eq_top_of_surjective ht)
  refine ⟨(project sp e).comp (S.comp (includeBand sp)),fun y => ?_,fun g y => project_rotate sp e g _⟩
  have h₁ : T (S (includeBand sp y)) = includeBand sp y := DFunLike.congr_fun hS _
  have hx : (T (S (includeBand sp y))).val ∈ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed
      sp.system sp.orthogonal := by rw [h₁]; exact y.property.2
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    projection_of_fixed sp e h _ hx,h₁]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
