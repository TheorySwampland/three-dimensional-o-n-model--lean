module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Magnetic

/-! Two upper envelopes in base-two logarithms. The running maximum
of their difference records the accumulated relative cost of a charge
pair. Exponents of dyadic radii start at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open MeasureTheory Filter NonGaussian Budget Qualification
open scoped Classical

abbrev State := ProbabilityMeasure (SpinConfiguration 2)

def peak (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ f

def smooth (f : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : ℝ :=
  peak (fun i => f i + ρ * i) j - ρ * j

def mass (ν : State) := dyadicLog (boxSum ν)

def density (ν : State) (j : ℕ) := mass ν j - 3 * j

def charge (ν : State) := dyadicLog (amplitude ν)

def loss (ν : State) (ρ : ℝ) (j : ℕ) : ℝ :=
  smooth (density ν) ρ j - smooth (charge ν) ρ j

def saved (ν : State) (ρ : ℝ) := peak (loss ν ρ)

def count (E : Set ℕ) (i j : ℕ) := ((Finset.Ico i j).filter (· ∈ E)).card

def Frequent (E : Set ℕ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ j : ℕ in atTop, γ * j ≤ (count E 0 j : ℝ)

def Pays (E : Set ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ L : ℕ, 0 < L ∧ ∀ i j : ℕ, i + L ≤ j →
    γ * ((j : ℝ) - i) ≤ (count E i j : ℝ) → v i + 1 ≤ v j

def events (ν : State) (p ε : ℝ) : Set ℕ :=
  {j | IsRecord (mass ν) p j ∧ ε ≤ Charge.gap ν (2^j)}

def HasGain (v : ℕ → ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ ∀ j : ℕ, δ * j ≤ v j + C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
end
