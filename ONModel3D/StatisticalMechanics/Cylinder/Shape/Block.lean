module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Cone
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Cube

/-! The spin sum smoothed over all translates of a cube at one intermediate length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}
open Typical (cube)

def block {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T) (n : ℕ)
    (σ : T → Spin N) :=
  ∑ i : Fin N, ∑ x : T, (((cube n).card : ℝ)⁻¹ *
    ∑ y ∈ cube n, (σ (x + p y)).val i) ^ 2

def Block (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
    ∃ n : ℕ, 0 < n ∧ (L.val:ℝ) ^ (9/10:ℝ) ≤ 2 * n ∧ (n:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ) ∧
      variance (block (prismMap (r * L.val) L.val) n) (ensemble N L β ρ m r t) ≤
        C * volume L r * (L.val:ℝ) ^ (19/20:ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
