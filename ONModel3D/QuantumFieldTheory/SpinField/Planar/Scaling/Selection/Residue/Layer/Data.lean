module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Actual

/-! Actual inputs on a visit, all in the letter variable. Neither the
analytic replacement nor the degree of the resolution appears in these
conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]

def ReferenceData.replace (S : ReferenceData X E V U T) (f : X → X) : ReferenceData X E V U T :=
  { S with f := f }

/-- The scalar law data, period table and physical response before
the change of variables. The displacement is the true constant
coefficient of the letter step. -/
structure Layer (S : ReferenceData X E V U T) (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ)
    (h : X → H) (l : Filter ℕ) (x : ℕ → E) (w ε : ℕ → ℝ) (B Λ : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] where
  read : Λ → X
  channel : Λ → Λ
  raw : Family ℕ X V
  u : Family ℕ X X
  observed : Observations l b F w h S.Z read channel raw u
  letter : BoundedCoeff l u
  Q : Family ℕ X V
  corrected : BoundedCoeff l Q
  correction : Multiple l w (Q - raw) u
  base : ∀ᶠ n in l, x n = S.detector (origin (Q n) - S.Z 0)
  column : LowerBound l (S.column Q)
  step : Family ℕ X E
  measured : ∀ᶠ n in l, origin (step n) = x (n+1) - x n
  bounded : BoundedCoeff l step
  translate : Secant.Step l w (S.column Q) u step
  velocity : ℕ → B
  response : B →ₗ[ℝ] X
  injective : Function.Injective response
  upper : (fun n => origin (u n)) =O[l] w
  lower : ∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖velocity n‖
  first : ∀ η > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n →
    ‖origin (u n) - response (velocity n)‖ ≤ η * w n
  op : Operator E T
  bound : ∃ C, op.Bounds C
  compatible : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible op z
  p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)
  d : FormalMultilinearSeries ℝ V (E →L[ℝ] E)
  table : HasFPowerSeriesAt S.W p (S.Z 0)
  drift : HasFPowerSeriesAt S.D d (S.Z 0)
  table_eq : Modulo l w u (fun n => (S.L.compFormalMultilinearSeries (Q n)).derivSeries)
    ((fun n => substitute p (S.Z 0) (Q n)) ⋄ (fun n => (S.column Q n).derivSeries))
  drift_eq : Modulo l w u (fun n => (step n).derivSeries)
    ((fun n => substitute d (S.Z 0) (Q n)) ⋄ (fun n => (S.column Q n).derivSeries))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
