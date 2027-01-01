module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Price

/-! One bound for all generations used at a specified depth.
The caller controls the available length and the relation between
the clipping width and the change in the centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Set

def clearance (j : ℕ) := (1/10000000000:ℝ)/(2:ℝ)^j

structure Fits (β w l : ℝ) : Prop where
  lower : β ≤ w
  upper : 100 * (1000000000000:ℝ) * w ≤ l
  spacing : w^3 ≤ β^2/100000000

def Last (F : Readout) (h : ℝ) (k i : ℕ) (A : ℝ) :=
  Bounds A fun z =>
    let d := pitch h k z.1
    defect (F z) (cap z d (mark k i)) (cap z d (mark k (i+1)))

def Rate (F : Readout) : Prop :=
  ∀ ν > (0:ℝ), ∃ μ ∈ Ioo (0:ℝ) ν, ∃ m : ℕ,
    0 < 1/(m:ℝ) ∧ 1/(m:ℝ) < μ ∧ 1/(m:ℝ) < 1/10 ∧
    ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ (n : ℕ) (e : Bool) (k j : ℕ),
        let h := step n e
        let β := h/(2:ℝ)^j
        let w := Fan.width m β
        let A := D*β^(1+σ)
        h ∈ Ioc (0:ℝ) ε → 1 ≤ k → j ≤ k →
        Fits β w (clearance j) → w^(1-μ) ≤ clearance j →
        (j < k → Bounds A (hinge F h j)) ∧
        (j < k → ∀ i < 2^j, Branch F h k j i (8*A)) ∧
        (j = k → ∀ i < 2^k, Last F h k i A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
