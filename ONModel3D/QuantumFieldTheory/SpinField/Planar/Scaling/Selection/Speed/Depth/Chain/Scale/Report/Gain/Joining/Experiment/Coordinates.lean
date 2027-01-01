module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.OrbitPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Column

/-! Conjugate the real action on the auxiliary band through its orthonormal chart. The averaged spherical front then carries fixed coordinates to fixed polynomial columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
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

def rotate (g : Group3) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  (chart e).toContinuousLinearMap.comp
    ((turn g).comp (chart e).symm.toContinuousLinearMap)

theorem rotate_apply (g : Group3) (a : κ → ℝ) :
    rotate sp e g a = chart e (turn g ((chart e).symm a)) := rfl

theorem rotate_mul (g h : Group3) (a : κ → ℝ) :
    rotate sp e g (rotate sp e h a) = rotate sp e (g*h) a := by
  rw [rotate_apply,rotate_apply,ContinuousLinearEquiv.symm_apply_apply,← bandTurn_mul,rotate_apply]

def project : (κ → ℝ) →L[ℝ] κ → ℝ :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, rotate sp e g

theorem project_apply (a : κ → ℝ) :
    project sp e a = (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, rotate sp e g a := by
  rw [project,_root_.smul_apply,_root_.sum_apply]

theorem project_rotate (g : Group3) (a : κ → ℝ) :
    rotate sp e g (project sp e a) = project sp e a := by
  rw [project_apply,map_smul,map_sum]
  exact congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => rotate_mul sp e g h a)

theorem fixed_coordinates {F : Frame κ}
    (hc : Mark.Group.Band.Covariant sp e (Mark.column F ℝ)) {a : κ → ℝ}
    (ha : ∀ g, rotate sp e g a = a) : Fixed F a := by
  intro g
  obtain ⟨x,rfl⟩ := (chart e).surjective a
  have hx := ha g
  rw [rotate_apply,ContinuousLinearEquiv.symm_apply_apply] at hx
  have he := hc.expand g x
  rw [(chart e).injective hx] at he
  simpa only [Mark.fill_apply,Coordinate.component,Algebra.algebraMap_self,RingHom.id_apply] using he

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
