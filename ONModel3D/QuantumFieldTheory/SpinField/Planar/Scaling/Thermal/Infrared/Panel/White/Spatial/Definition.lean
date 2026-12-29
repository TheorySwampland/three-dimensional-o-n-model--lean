module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row

/-! # Predictions and free references at a common temperature -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Spatial (Reading)
open scoped Topology

def reference (b : Length.Band) (n : ℕ) (o : Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  XY.freeLaw b (move o (box (128*n)))

structure Control (b : Length.Band) (s : ℕ → ℝ) (C : ℝ) (r : ℕ) (F : Reading) : Prop where
  continuous : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) → Continuous (F n o x)
  nonneg : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) → ∀ σ, 0 ≤ F n o x σ
  upper : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) → ∀ σ, F n o x σ ≤ 2
  locality : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) →
    DependsOn (F n o x) (move o (box (2*n+1)) : Set Site)
  first : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) →
    (∫ σ, F n o x σ ∂(reference b n o).toMeasure) ≤ C * s n / s r
  compare : ∀ {m n o x y}, 2*r ≤ m → 2*r ≤ n → y ∈ move o (box n) →
    move y (box (2*m+1)) ⊆ move o (box (2*n)) →
    x ∈ move y (box m) → x ∈ move o (box n) → ∀ σ, F n o x σ ≤
      ∫ τ, F m y x τ ∂(updateLaw b (move o (box (2*n))) σ).toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
end
