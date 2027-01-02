module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Reflected
import Mathlib.Tactic.Ring

/-! Rescale one exterior reading through all the occupation steps. The
only extra charge is the norm of its scalar coefficient, taken once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum
open scoped Classical

variable {I J X Y A : Type} [CommRing A] [Algebra ℂ A]
    {G : Gas I} {S : Finset I} {H : Gas X} {T : Finset (Finset X)}
    {a : I → ℂ} {K j m n : ℕ} {u B p : ℝ} {x : ℂ}
    {P : Finset Y} {D : Finset I} {V : I → A} {W : J → A}
    {φ : A →ₗ[ℂ] ℂ} {s : Level G S a H T Y J K j u} {c : ℕ → ℝ}

theorem Level.Ready.rescale (h : s.Ready P D V W φ) (z : ℂ) :
    s.Ready P D V W (z • φ) := by
  intro Z hZ hA i hi u v ht hu hd
  exact congrArg (z * ·) (h Z hZ hA i hi u v ht hu hd)

theorem Retained.resize (h : Retained c K m u B j n p x) (z : ℂ) :
    Retained c K m u B j n (‖z‖*p) (z*x) := by
  induction h with
  | last h =>
    refine .last ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg z)).trans_eq (by ring)
  | visit s φ h₁ h₂ hj hp hc hc' hd hl hP hd' hl' hP' _ ih =>
    refine .visit s (z • φ) (h₁.rescale z) (fun e => (h₂ e).rescale z)
      hj (mul_nonneg (norm_nonneg z) hp) hc hc' hd hl hP hd' hl' hP' ?_
    intro e f
    rw [mul_assoc ‖z‖,mul_assoc ‖z‖]
    exact ih e f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
