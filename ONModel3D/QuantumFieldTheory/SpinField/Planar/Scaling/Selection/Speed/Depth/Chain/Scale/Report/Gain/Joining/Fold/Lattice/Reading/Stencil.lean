module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Crop
import Mathlib.Tactic.Ring

/-! Apply one finite stencil before conditioning and recover the top difference of the original reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move mem_move)
open Word.Survey (Sheet innerSheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Reference.Expansion ℕ A X} {s k m n j N : ℕ} {e : Site} {x : X}
    {S V : Finset Site}

def stencil (N : ℕ) (e : Site) (f : (↥(box n) → A) → ℝ) (m j : ℕ)
    (y : ↥(box (2*N)) → A) :=
  (fwdDiff 1)^[m] (fun t : ℕ => sample N e f t y) j

omit [Fintype A] in
theorem stencil_succ (N : ℕ) (e : Site) (f : (↥(box n) → A) → ℝ) (m j : ℕ) :
    stencil N e f (m+1) j = stencil N e f m (j+1) - stencil N e f m j := by
  funext y
  rw [stencil,Function.iterate_succ_apply']
  rfl

omit [Fintype A] in
theorem stencil_le {f : (↥(box n) → A) → ℝ} (hf : ∀ y, |f y| ≤ 1)
    (y : ↥(box (2*N)) → A) :
    |stencil N e f m j y| ≤ (2:ℝ)^m := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero]
    exact sample_le hf y
  | succ m ih =>
    rw [stencil_succ, Pi.sub_apply, pow_succ', two_mul]
    exact (abs_sub ..).trans (add_le_add (ih (j := j+1)) (ih (j := j)))

theorem composed_sub {B C : Type} (f g : B → ℝ) (h : C → B) :
    (f-g) ∘ h = (f ∘ h) - (g ∘ h) := rfl

theorem w_sub (f g : (↥S → A) → ℝ) :
    w U s k x e (f-g) = w U s k x e f - w U s k x e g := by
  simp only [w,read,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

theorem Compatible.stencil_eq (hU : Compatible U) (he : ‖e‖ ≤ 1)
    (f : (↥(box n) → A) → ℝ) (hj : j+m+n ≤ 2*N) :
    w U s k x e (stencil N e f m j ∘ innerSheet N) =
      (fwdDiff 1)^[m+1] (fun i : ℕ => read U s k x (i • e) f) j := by
  induction m generalizing j with
  | zero => exact hU.sample_eq he f (by omega)
  | succ m ih =>
    rw [stencil_succ,composed_sub,w_sub,
      Function.iterate_succ_apply',fwdDiff,ih (j := j+1) (by omega),ih (j := j) (by omega)]

variable [MeasurableSpace A] {q : Letters A} {δ : ℝ}

theorem predict_sub (f g : (↥(box (2*N)) → A) → ℝ) :
    predict q N (f-g) = predict q N f - predict q N g := by
  funext y
  simp only [predict,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem Restores.difference (h : Restores q U s k x e N δ)
    {f : (↥(box n) → A) → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    |w U s k x e (stencil N e f m j ∘ innerSheet N) -
      w U s k x e (predict q N (stencil N e f m j))| ≤ (2:ℝ)^m*δ := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero,one_mul]
    exact h (sample N e f j) (sample_le hf)
  | succ m ih =>
    rw [stencil_succ,composed_sub,w_sub,predict_sub,w_sub,
      sub_sub_sub_comm, pow_succ',mul_assoc,two_mul ((2:ℝ)^m*δ)]
    exact (abs_sub ..).trans (add_le_add (ih (j := j+1)) (ih (j := j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
