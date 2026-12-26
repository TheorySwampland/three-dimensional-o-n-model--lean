module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Setup

/-! At a fixed dyadic separation the magnetic reading converges on the
whole mesh sequence. Only its lower comparison needs an inner record.
No uniformity in the onset of convergence is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap

open NonGaussian Scaling.Collision Split Triple Filter
open Fusion (Slope)
open scoped Topology

def initial : Slope := ⟨13/8, by constructor <;> norm_num⟩

def Test (ν : State) (ρ : Slope) (H : ℝ) : Prop :=
  ∃ (c C : ℝ) (M : ℕ), 0 < c ∧ 0 < C ∧ ∀ m ≥ M, ∃ (a : ℕ → ℝ) (p : ℝ),
    Tendsto a atTop (𝓝 p) ∧ ∀ᶠ i : ℕ in atTop,
      a i ≤ C * (rate ν (i+m) / rate ν i)^2 ∧
      (Record ρ ν H i → c * (rate ν (i+m) / rate ν i)^2 ≤ a i)

def Compare (ν : State) (ρ : Slope) (H : ℝ) : Prop :=
  ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ m ≥ M, ∃ s : ℝ, ∀ᶠ i : ℕ in atTop,
    Log.excess ν (i+m) - Log.excess ν i ≤ s + C ∧
    (Record ρ ν H i → s - C ≤ Log.excess ν (i+m) - Log.excess ν i)

def Select (ν : State) (H : ℝ) : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, ∃ᶠ i : ℕ in atTop, Record initial ν H i ∧
    Budget.IsRecord (Growth.History.charge ν) (-(13/8)) (i+m)

def Complete (ν : State) (ρ : Slope) (H : ℝ) : Prop := ∀ i : ℕ, Record ρ ν H i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap
end
