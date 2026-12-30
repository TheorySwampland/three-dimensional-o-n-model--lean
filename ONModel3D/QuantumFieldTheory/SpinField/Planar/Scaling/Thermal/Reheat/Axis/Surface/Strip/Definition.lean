module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip

/-! Signed tests for separated patches on rows with their own temperatures.
The nested sampling filter keeps the temperature fixed within each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter
open Equator.Loop.Time Equator.Loop.Time.Light
open Ultra
open Length (Band)

open Light.Plane (speed Framed nested nested_le)
open Surface.Plane (Hilbert realize transfer)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

/-- Test a single ordered pair of readings against physical inputs.
The two lattice vectors may be chosen after fixing the physical states. -/
def Tested (s : ℝ) (X Y : operators Wave.Layer) : Prop :=
  ∀ x y : Hilbert b hv ht, ∃ u v : sections Wave.Layer,
    vector V u = realize b hv ht x ∧ vector V v = realize b hv ht y ∧
    ∀ odd, Frequency.Vanishes (fun p => transfer (b p.1) p) V (speed t) s X Y u v odd

/-- The time test for bounded sets on opposite sides of a fixed positive
gap along one coordinate. No connectedness is imposed on either support. -/
def StripTest (b : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) : Prop :=
  ∀ {Q P : Patch}, Framed (nested U W) t Q → Framed (nested U W) t P →
    ∀ {j : Fin 2} {σ δ : ℝ}, (σ = 1 ∨ σ = -1) → 0 < δ →
      (∀ᶠ p : Index in nested U W, ∀ x ∈ Q p.1 p.2.1, ∀ y ∈ P p.1 p.2.1,
        δ * Real.exp (t p.1) ≤ σ * ((y j:ℝ) - (x j:ℝ))) →
        ∀ X Y, Wave.On (nested U W) Q X → Wave.On (nested U W) P Y →
          ∃ s : ℝ, 0 < s ∧ Tested b (nested_le U hW) ht s X Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
