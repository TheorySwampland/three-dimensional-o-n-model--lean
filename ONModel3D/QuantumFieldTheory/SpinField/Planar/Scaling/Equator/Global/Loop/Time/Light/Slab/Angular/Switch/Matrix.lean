module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Period
public import Mathlib.Data.Matrix.Mul

/-! # A finite angular matrix unit acts by a single row selection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Classical

variable {T : Type*} [DecidableEq T] {n : ℕ} {s : Finset Bit}
  (q : Sweep.Site → T) (hfit : ∀ j ∈ s, j.2 < n) (x y : Row s)

/-- Matrix unit from the source row to the updated row on a finite periodic field. -/
def unitPeriod : Matrix (T → Bits n) (T → Bits n) ℂ :=
  fun u v => if hitPeriod q hfit x u ∧ v = writePeriod q y u then 1 else 0

variable [Fintype T]

/-- On the source event the matrix unit evaluates its input at the unique
written configuration. Off the source event its row is zero. -/
theorem unitPeriod_mulVec (f : (T → Bits n) → ℂ) (u : T → Bits n) :
    (unitPeriod q hfit x y *ᵥ f) u =
      if hitPeriod q hfit x u then f (writePeriod q y u) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : hitPeriod q hfit x u
  · simp [unitPeriod, h]
  · simp [unitPeriod, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
