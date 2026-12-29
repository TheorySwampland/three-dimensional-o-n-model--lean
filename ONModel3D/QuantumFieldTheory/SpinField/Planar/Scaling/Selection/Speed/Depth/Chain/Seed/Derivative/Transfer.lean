module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation commutes with each finite private channel update.
The same signed table then gives the derivative of every detector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open MeasureTheory Reference
open scoped Classical

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {b : ℕ}
    {Y : ℝ → Letters A} {t : ℝ} {q : Table A}

theorem iterate_derivative (K : Channel b A) (k : ℕ)
    (h : ∀ V x, HasDerivAt (fun u => entries (Y u) V x) (q V x) t) :
    ∀ (V : Finset Site) (x : ↥V → A),
      HasDerivAt (fun u => entries (K.push^[k] (Y u)) V x) ((K.advance^[k] q) V x) t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro V x
    simp only [Function.iterate_succ_apply',K.update,Channel.advance]
    exact HasDerivAt.fun_sum fun y _ => (ih (K.support V) y).mul_const ((K.block V y).mass x)

theorem detector_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Channel b A) (k : ℕ)
    (h : ∀ V x, HasDerivAt (fun u => entries (Y u) V x) (q V x) t)
    (D : Detector A X) :
    HasDerivAt (fun u => D.read (K.push^[k] (Y u))) (D.eval (K.advance^[k] q)) t := by
  simp only [Detector.read,Detector.eval]
  exact HasDerivAt.fun_sum fun x _ => (iterate_derivative K k h D.sites x).smul_const (D.test x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
