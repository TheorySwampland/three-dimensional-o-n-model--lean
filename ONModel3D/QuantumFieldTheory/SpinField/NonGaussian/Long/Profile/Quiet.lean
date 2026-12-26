module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Gap

/-! The summed deficit is read on a specified family of scales
after any fixed enlargement of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile

open Filter MeasureTheory Threshold
open Critical (Spacing)
open scoped Topology

def deficitAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (k n : ℕ) : ℝ :=
  Margin.quad (box (k*2^n)) (Bridge.deficit ν) /
    ((↑(2^n:ℕ) : ℝ)^3 * boxSum ν (2^n))^2

def Quiet (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : ℕ → Prop) : Prop :=
  ∀ j k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, P n → deficitAt ν k (n+j) < ε

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}

theorem Quiet.of_vanishing (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (P : ℕ → Prop) : Quiet ν P := by
  intro j k hk ε he
  have ht : Tendsto (fun n : ℕ => deficitAt ν k (n+j)) atTop (𝓝 0) :=
    (Charge.boxDeficit_mul hν hF hW hk).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp
        (tendsto_add_atTop_nat j))
  exact (ht.eventually (gt_mem_nhds he)).mono fun _ hh _ => hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile
end
