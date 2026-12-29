module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Continuity of the trace norm and of fidelity along positive
semidefinite real matrices, including singular limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def fidelity (P Q : Matrix I I ℝ) : ℝ :=
  nuclear (CFC.sqrt P * CFC.sqrt Q)

theorem fidelity_nonneg (P Q : Matrix I I ℝ) : 0 ≤ fidelity P Q :=
  nuclear_nonneg _

theorem continuous_nuclear : Continuous (nuclear (I := I)) := by
  have h := (CFC.continuous_abs : Continuous (CFC.abs : Matrix I I ℝ → Matrix I I ℝ)).matrix_trace
  simp only [CFC.abs,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at h
  unfold nuclear
  exact h

theorem fidelity_limit {ι : Type*} {l : Filter ι} {P Q : ι → Matrix I I ℝ}
    {p q : Matrix I I ℝ} (hp : Tendsto P l (𝓝 p)) (hq : Tendsto Q l (𝓝 q))
    (hp' : ∀ᶠ i in l, 0 ≤ P i) (hq' : ∀ᶠ i in l, 0 ≤ Q i)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) :
    Tendsto (fun i => fidelity (P i) (Q i)) l (𝓝 (fidelity p q)) := by
  have hs {R : ι → Matrix I I ℝ} {r : Matrix I I ℝ} (hr : Tendsto R l (𝓝 r))
      (hr' : ∀ᶠ i in l, 0 ≤ R i) (hr₀ : 0 ≤ r) :
      Tendsto (fun i => CFC.sqrt (R i)) l (𝓝 (CFC.sqrt r)) :=
    (CFC.continuousOn_sqrt r hr₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R hr hr')
  exact continuous_nuclear.continuousAt.tendsto.comp ((hs hp hp' hp₀).mul (hs hq hq' hq₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
