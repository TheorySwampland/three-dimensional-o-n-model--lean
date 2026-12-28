module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Deletion

/-! # Spatial predictions on translated boxes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}

abbrev Reading := ℕ → Site → Site → SpinConfiguration 2 → ℝ

def reference (n : ℕ) (o : Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  XY.freeLaw betaChi (move o (box (128*n)))

def average (F : Reading) (n : ℕ) (o : Site) (σ : SpinConfiguration 2) : ℝ :=
  (∑ x ∈ move o (box n), F n o x σ) / (move o (box n)).card

structure Scale (s : ℕ → ℝ) (β C : ℝ) : Prop where
  pos : 0 < β
  small : β < 3
  constant : 1 ≤ C
  positive : ∀ n, 1 ≤ n → 0 < s n
  ratio : ∀ m n, 1 ≤ m → m ≤ n → s m / s n ≤ C * ((n:ℝ)/m)^β

structure Control (s : ℕ → ℝ) (C : ℝ) (r : ℕ) (F : Reading) : Prop where
  continuous : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) → Continuous (F n o x)
  nonneg : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) → ∀ σ, 0 ≤ F n o x σ
  upper : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) → ∀ σ, F n o x σ ≤ 2
  locality : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) →
    DependsOn (F n o x) (move o (box (2*n+1)) : Set Site)
  first : ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) →
    (∫ σ, F n o x σ ∂(reference n o).toMeasure) ≤ C * s n / s r
  compare : ∀ {m n o x y}, 2*r ≤ m → 2*r ≤ n → y ∈ move o (box n) →
    move y (box (2*m+1)) ⊆ move o (box (2*n)) →
    x ∈ move y (box m) → x ∈ move o (box n) → ∀ σ, F n o x σ ≤
      ∫ τ, F m y x τ ∂(updateLaw betaChi (move o (box (2*n))) σ).toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
