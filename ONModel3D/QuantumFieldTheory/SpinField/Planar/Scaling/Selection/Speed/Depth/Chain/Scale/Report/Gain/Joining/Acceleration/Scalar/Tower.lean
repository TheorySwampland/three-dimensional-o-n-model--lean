module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Tower
import Mathlib.Tactic.Positivity

/-! Transport the linear identities and bounds of the
two-sided recursion, including the restricted high estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem coordinates {z w : Hull E} (h : real E z = real E w) (h' : imag E z = imag E w) :
    z = w := by
  exact (decompose z).symm.trans (by rw [h,h',decompose])

variable (d : Data E F)

def tower : Data (Hull E) (Hull F) where
  Q j := (extend (d.Q j)).restrictScalars ℝ
  S j := (extend (d.S j)).restrictScalars ℝ
  A j := (extend (d.A j)).restrictScalars ℝ
  R j := (extend (d.R j)).restrictScalars ℝ
  J := (extend d.J).restrictScalars ℝ
  project j x := by
    change extend (d.Q j) (extend (d.S j) x) = x
    apply coordinates <;> simp only [extend_real,extend_imag,d.project]
  start x := by
    change extend (d.Q 0) (extend d.J x) = x
    apply coordinates <;> simp only [extend_real,extend_imag,d.start]
  right j x := by
    change extend (d.Q (j+1)) (extend (d.A j) (extend (d.S j) (extend (d.R j) x))) = x
    apply coordinates <;> simp only [extend_real,extend_imag,d.right]

theorem tower_lift (j : ℕ) : (tower d).lift j = (extend (d.lift j)).restrictScalars ℝ := by
  cases j with
  | zero => rfl
  | succ j =>
    apply ContinuousLinearMap.ext
    intro x
    change extend (d.A j) (extend (d.S j) (extend (d.R j) x)) = extend (d.lift (j+1)) x
    apply coordinates <;> simp only [extend_real,extend_imag,Data.lift,
      ContinuousLinearMap.comp_apply]

theorem tower_bounds {C b D γ : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hd : d.Bounds C b D γ) : (tower d).Bounds C b D γ where
  read j := (extend_norm _).trans (hd.read j)
  insert j := (extend_norm _).trans (hd.insert j)
  lift j := by rw [tower_lift]; exact (extend_norm _).trans (hd.lift j)
  back j := (extend_norm _).trans (hd.back j)
  high j := kernel (by positivity) (d.Q j) (d.A j) (hd.high j)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
