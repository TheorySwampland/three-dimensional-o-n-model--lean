module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Cut

/-! Comparison at two radii and its exponential version along the dyadic scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open Sensor (table)

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M L : ℝ} (hle : L ≤ M) (Δ : ℝ) (a : Spacing) (x : Point 2) (μ : FieldLaw 2)

structure Agreement (E : ℝ) : Prop where
  near : ∀ n : ℕ, 2 ≤ n → n ≤ 3 →
    Near (Grid.Net.law H).toMeasure μ (table W H k hk M Δ a x) (table W H k hk L Δ a x)
      (Grid.Net.includeIndex k hle) L n E
  far : ∀ n : ℕ, 2 ≤ n → n ≤ 3 →
    Far (Grid.Net.law H).toMeasure μ (table W H k hk M Δ a x) M L n E

def Decay (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (μ : FieldLaw 2) : Prop :=
  ∃ D q : ℝ, 0 ≤ D ∧ 0 < q ∧ ∀ (a : Spacing) (x : Point 2) (n : ℕ),
    Agreement W H k hk (pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (Nat.le_succ n))
      Δ a x μ (D * Real.exp (-3 * (q * (2:ℝ)^(n+1))))

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
