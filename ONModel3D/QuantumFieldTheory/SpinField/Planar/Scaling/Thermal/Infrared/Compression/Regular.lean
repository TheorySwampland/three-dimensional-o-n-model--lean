module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows

/-! One common susceptibility record suffices for all three panel estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Length.Return (Active)
open Collision (State)
open Critical NonGaussian Filter QFTInfra.Foundation
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ℕ → State} {D : Set (Point 2)} {a : ℕ → Spacing}
    {A : ℕ → Set Site} {Tests : ℕ → (Ω → ℝ) → Prop}
    {z : ℕ → Spacing} {η L B : ℝ}

theorem of_regular (hν : ∀ i, Active (ν i)) (ha : Vanishing a)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ A > (0:ℝ), ∀ᶠ i in atTop, ∀ r : ℕ, (r:ℝ) ≤ A * (a i).val⁻¹ →
      Charge.Regular (boxSum (ν i)) (3/2+η) L r)
    (hB : 0 < B) (hb : ∀ᶠ i : ℕ in atTop,
      Critical.amplitude (ν i) (meshRadius (a i)) ≤ B * (a i).val ^ 3 * (z i).val)
    (hs : Moving.Noisy ν D a A Tests) : Moving.Approximation ν D z a A Tests :=
  approximation hν ha (White.price hν ha hη hL hg) (White.weak hν ha hη hL hg)
    (White.rows_of_regular hν ha hη hL hg) hB hb hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
