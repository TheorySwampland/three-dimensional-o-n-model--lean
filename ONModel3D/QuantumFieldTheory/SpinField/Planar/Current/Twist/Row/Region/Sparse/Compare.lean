module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Choice

/-! A uniform comparison only on interior marks. The margin may
depend on the distance and the two radii use the same history cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked (Wide)

def Compared (l : ℕ) (δ a α H ρ C : ℝ) : Prop :=
  ∀ d : ℕ, 10 ≤ d → ∃ L : ℕ,
    ∀ᶠ s : ℕ in atTop, Record l s δ →
      ∀ i j : ℕ, i+d=j → L ≤ i → j+L ≤ Nat.log 2 s →
        (↑(Nat.log 2 s - j : ℕ):ℝ) ≤ a * (Nat.log 2 s:ℝ) →
        Charge.Regular (X betaChi) (1+α) H (2^i) →
        Charge.Regular (X betaChi) (1+α) H (2^j) →
        Wide α ρ C critical i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
