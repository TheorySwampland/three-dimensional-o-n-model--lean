module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound a signed exterior functional by the real first moment on its terminal ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Finset PowerSeries WordJet TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {P : Kernel Ω I}
    {k : ℕ} {r δ η F G A B H : ℝ} {f g : I → Direction}

variable {X J : Type} [Fintype X] [Fintype J] {S : Finset Site}
    {V : Model (↥S → X)} {T : Kernel (↥S → X) I}
    {U : Kernel (↥S → X) J}
    {a : J → Direction}

theorem controlled (hc : V.Faithful (U.join T) k r δ η)
    (hd : 0 ≤ δ) (ha : 0 ≤ A) (hu : ∀ i, testNorm k r (a i) ≤ A) :
    Controlled V T k r δ η A (reading V (report U a) T) := by
  intro u H hH h
  rw [reading_apply,report_mul]
  refine (hc.bound _ (mul_nonneg ha hH) (fun z =>
    (map_mul_le_mul ..).trans (mul_le_mul (hu z.1) (h z.2) (apply_nonneg ..) ha))).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (joint_fare U T u a hu)
    (by positivity : 0 ≤ 1+δ)) le_rfl).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
