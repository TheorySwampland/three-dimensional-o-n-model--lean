module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence

/-!
# Ordered magnetic moments before Gaussian noise

The same window may occur any number of times. The sensor index
includes the color component when the table is vector valued.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {I Ω : Type*} [MeasurableSpace Ω]

def Moments (ν : ProbabilityMeasure Ω) (S T : I → Ω → ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ m : ℕ, m < n → ∀ i : Fin m → I,
    |(∫ ω, ∏ j, S (i j) ω ∂ν.toMeasure) - (∫ ω, ∏ j, T (i j) ω ∂ν.toMeasure)| ≤ δ

variable {ν : ProbabilityMeasure Ω} {S T U : I → Ω → ℝ} {n : ℕ} {δ ε : ℝ}

theorem Moments.symm (h : Moments ν S T n δ) : Moments ν T S n δ := by
  intro m hm i
  rw [abs_sub_comm]
  exact h m hm i

theorem Moments.trans (h : Moments ν S T n δ) (g : Moments ν T U n ε) :
    Moments ν S U n (δ + ε) := by
  intro m hm i
  exact (abs_sub_le _ _ _).trans (add_le_add (h m hm i) (g m hm i))

theorem Moments.mono (h : Moments ν S T n δ) {m : ℕ} (hm : m ≤ n) (hd : δ ≤ ε) :
    Moments ν S T m ε := fun k hk i => (h k (hk.trans_le hm) i).trans hd

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
