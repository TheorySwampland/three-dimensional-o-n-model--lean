module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Penalty
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! Real tests of the coordinates outside the common plane,
os/vector/patch.md, lines 58–67 and continuity/last-axis.md, lines 22–34. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter
open scoped Topology

open MeasureTheory LeeYang PhaseDiagram Capacity
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge (spinProj Disc)

variable {I : Type} {N : ℕ+} {a j : Fin N} {S T : Finset I}
    {F G W : (I → Spin N) → ℝ}

def Observed (a j : Fin N) (S : Finset I) (F : (I → Spin N) → ℝ) : Prop :=
  ∀ σ τ, (∀ i ∈ S, spinProj a j (σ i) = spinProj a j (τ i)) → F σ = F τ

theorem Observed.mono (hf : Observed a j S F) (h : S ⊆ T) :
    Observed a j T F := fun σ τ he => hf σ τ fun i hi => he i (h hi)

theorem Observed.mul (hf : Observed a j S F) (hg : Observed a j S G) :
    Observed a j S (fun σ => F σ * G σ) :=
  fun σ τ h => congrArg₂ (· * ·) (hf σ τ h) (hg σ τ h)

variable [Fintype I]

def probe (a j : Fin N) (b : I → ℝ) (z : I → Fin N → ℝ) (σ : I → Spin N) : ℝ :=
  Real.exp (penalty a j b z σ)

theorem continuous_probe (a j : Fin N) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (z : I → Fin N → ℝ) : Continuous (probe a j b z) :=
  (allowed_penalty a j hb z).admits.1.rexp

theorem probe_pos (a j : Fin N) (b : I → ℝ) (z : I → Fin N → ℝ) (σ : I → Spin N) :
    0 < probe a j b z σ := Real.exp_pos _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
