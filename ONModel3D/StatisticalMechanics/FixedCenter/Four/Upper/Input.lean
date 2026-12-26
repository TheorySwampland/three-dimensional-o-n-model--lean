module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Definition

/-! Pointwise conditional inputs to the two-endpoint estimates.
The decomposition witnesses themselves need no measurable selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper

open Matrix

variable {I : Type} [Fintype I]

abbrev Basic (d : Data I) (h : ℝ) :=
  Marked.Basic d.x d.A d.B d.H d.K (fun _ => h)

/-- The regular part has bounded squared mass. The residual has a
positive-semidefinite majorant whose diagonal is represented by `d`. -/
def Normal (K : Matrix I I ℝ) (U V : ℝ) : Prop :=
  ∃ (g : I → I → ℝ) (d : I → ℝ), (∀ i, 0 ≤ d i) ∧
    (∀ i j, K i j ≤ g i j + d i + d j) ∧
    (∑ i, ∑ j, g i j ^ 2) ≤ U ∧ (∑ i, d i ^ 2) ≤ V

/-- The spectral bins. The smallest width is separated from the
magnetization scale to estimate the second column test. -/
def Groups (K : Matrix I I ℝ) (M L E F : ℝ) : Prop :=
  ∃ (m : ℕ) (v : ℕ → ℝ) (bin : I → ℕ),
    (m : ℝ) + 1 ≤ L ∧ (∀ i, bin i ≤ m) ∧
    (∀ j ≤ m, 0 ≤ v j) ∧
    (∀ j ≤ m, M / L ^ 4 ≤ Real.sqrt (v j)) ∧
    (∀ j ≤ m, Real.sqrt (v j) ≤ 2) ∧ Real.sqrt (v 0) ≤ M / L ^ 2 ∧
    (∀ j ≤ m, ∀ c : I → ℝ, 0 ≤ c → (∀ i, bin i ≠ j → c i = 0) →
      c ⬝ᵥ K *ᵥ c ≤ 8 * v j * (∑ i, c i) ^ 2 + L ^ 20 / M ^ 4 * ∑ i, c i ^ 2) ∧
    (∑ i, if bin i = 0 then 0 else v (bin i) ^ 2) ≤ E ∧
    (∑ i, ∑ j, max (K i j - 4 * Real.sqrt (v (bin i) * v (bin j))) 0 ^ 2) ≤ F

def atypical (M x : ℝ) := if M / 2 ≤ x ∧ x ≤ 2 * M then 0 else x ^ 2 + M ^ 2

def tail (M : ℝ) (x : I → ℝ) := ∑ i, atypical M (x i)

structure Columns (d : Data I) (u L : ℝ) : Prop where
  high : ∀ j, u ^ 10 ≤ d.x j → ∀ c : I → ℝ, 0 ≤ c →
    (∑ i, c i * d.H i j) ≤ L * d.x j * ((∑ i, c i * d.x i) + Real.sqrt (c ⬝ᵥ d.K *ᵥ c))
  low : ∀ j, u ^ 10 ≤ d.x j → ∀ c : I → ℝ, 0 ≤ c →
    d.x j * ((∑ i, c i * d.x i) - L * Real.sqrt (c ⬝ᵥ d.K *ᵥ c)) ≤
      ∑ i, c i * Real.sqrt (d.B i j * (d.B i j + 2 * d.K i j))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
