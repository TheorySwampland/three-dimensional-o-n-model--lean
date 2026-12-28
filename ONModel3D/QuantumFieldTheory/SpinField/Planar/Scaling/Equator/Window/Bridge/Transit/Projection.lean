module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Time
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word

/-! Transfer a comparison from every intact inner box to a
terminal exponential reading supported outside a larger box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Chain
open Record.Contact (around)
open scoped ENNReal

def Projection (L : ℕ) : Prop :=
  ∀ (i : ℕ) (Λ : Finset Site) (z : Site) (v : ↥Λ → ℝ),
    0 ≤ v → (∀ x : ↥Λ, x.val ∈ around z (L*2^i) → v x = 0) →
    ∀ (k l : Kernel ↥Λ) (c : ℝ≥0∞),
    let g := freeGraph betaChi_pos.le Λ
    (∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      act k (Z g) q ≤ c * act l (Z g) q) →
    act k (fun r => ENNReal.ofReal (Real.exp (∑ x, v x*r x)) * Z g r) 1 ≤
      4*c * act l (fun r => ENNReal.ofReal (Real.exp (∑ x, v x*r x)) * Z g r) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
