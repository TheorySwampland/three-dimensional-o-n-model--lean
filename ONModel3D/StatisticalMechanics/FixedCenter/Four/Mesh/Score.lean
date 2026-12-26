module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Exponential
import Mathlib.Tactic

/-! The one-time tests for an arbitrary subset of mesh intervals, including the
complete forward and backward exponential entropy tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

variable [DecidableEq ι] {a : Fin m → State ι → State ι}

theorem forward_on (hΔ : 0 < Δ) (ha : ∀ j, Measurable (a j)) (S : Finset (Fin m)) :
    let f := fun W => Real.exp (∑ j ∈ S, score Δ (a j (X W j.val)) (W j))
    Integrable f (law m ι Δ) ∧ (∫ W, f W ∂law m ι Δ) ≤ 1 := by
  let c (j : Fin m) (y : Path m ι) := a j (fun i => y (j.castSucc,i))
  have hc (j) : Measurable (c j) :=
    (ha j).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (j.castSucc,i))
  have he (j : Fin m) (W : Sample m ι) :
      c j (watch false j W) = a j (X W j.val) := by
    simp [c,watch,clock]
  have hu := exponential hΔ hc false S
  simp only [Controlled,total,he] at hu
  exact hu

theorem backward_on (hΔ : 0 < Δ) (ha : ∀ j, Measurable (a j)) (S : Finset (Fin m)) :
    let f := fun W => Real.exp (∑ j ∈ S, score Δ (a j (X W (j.val+1))) (residual W j))
    Integrable f (law m ι Δ) ∧ (∫ W, f W ∂law m ι Δ) ≤ 1 := by
  let c (j : Fin m) (y : Path m ι) := a j (fun i => y (j.succ,i))
  have hc (j) : Measurable (c j) :=
    (ha j).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (j.succ,i))
  have he (j : Fin m) (W : Sample m ι) :
      c j (watch true j W) = a j (X W (j.val+1)) := by
    simp [c,watch,clock]
  have hu := exponential hΔ hc true S
  simp only [Controlled,total,he] at hu
  exact hu

theorem forward_le (hΔ : 0 < Δ) (ha : ∀ j, Measurable (a j)) :
    Integrable (fun W => Real.exp (forward Δ a W)) (law m ι Δ) ∧
      (∫ W, Real.exp (forward Δ a W) ∂law m ι Δ) ≤ 1 :=
  forward_on hΔ ha univ

theorem backward_le (hΔ : 0 < Δ) (ha : ∀ j, Measurable (a j)) :
    Integrable (fun W => Real.exp (backward Δ a W)) (law m ι Δ) ∧
      (∫ W, Real.exp (backward Δ a W) ∂law m ι Δ) ≤ 1 :=
  backward_on hΔ ha univ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
