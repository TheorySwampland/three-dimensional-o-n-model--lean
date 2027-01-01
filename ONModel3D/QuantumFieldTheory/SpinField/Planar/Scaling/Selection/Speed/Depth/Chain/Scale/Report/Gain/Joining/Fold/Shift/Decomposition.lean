module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Conditional
import Mathlib.Tactic.Ring

/-! At the full exterior the local centering leaves only a factorization error and two changes of projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω I J Z : Type} [Fintype Ω] {p : Law Ω}
    {a : Ω → I} {b : Ω → J} {c : Ω → Z}
    {V W K F T : Ω → Direction} {k r : ℕ} {A B D H R S E L : ℝ}

def gap (p : Law Ω) (a : Ω → I) (c : Ω → Z) (F : Ω → Direction) (x : Ω) :=
  project univ p.mass c F x - project univ p.mass a F x

theorem inner (ha : ∀ x y, c x = c y → a x = a y)
    (hk : ∀ x, constantCoeff (K x) = 1) (F : Ω → Direction) (p : Law Ω) (x : Ω) :
    project univ p.mass c (fun y => K y * centeredTest p a K F y) x =
      gap p a c (fun y => K y*F y) x - gap p a c K x * conditional p.mass a K F x := by
  have h₀ : ∀ x y, c x = c y → conditional p.mass a K F x = conditional p.mass a K F y :=
    fun x y h => conditional_same _ _ _ (ha x y h)
  simp only [centeredTest,mul_sub,project_sub,gap]
  rw [project_mul (b := c) _ K h₀,sub_mul,
    mul_comm (project univ p.mass a K x),normalize p.positive hk]
  ring

theorem split (ha : ∀ x y, c x = c y → a x = a y)
    (hk : ∀ x, constantCoeff (K x) = 1) (hv : ∀ x y, c x = c y → V x = V y)
    (p : Law Ω) (F W : Ω → Direction) (x : Ω) :
    project univ p.mass c (fun y => W y * centeredTest p a K F y) x =
      project univ p.mass c (fun y => (W y-K y*V y) * centeredTest p a K F y) x +
      (gap p a c (fun y => K y*F y) x - gap p a c K x * conditional p.mass a K F x) * V x := by
  have he : (fun y => (W y-K y*V y) * centeredTest p a K F y) =
      (fun y => W y * centeredTest p a K F y - (K y * centeredTest p a K F y) * V y) := by
    funext y
    ring
  rw [he,project_sub,project_mul (b := c) _ _ hv, inner ha hk,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
