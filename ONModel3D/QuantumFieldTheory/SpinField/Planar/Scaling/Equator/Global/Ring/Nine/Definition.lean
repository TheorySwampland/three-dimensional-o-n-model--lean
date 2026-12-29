module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask.Definition

/-! Uniform conditional information for the central rectangle of a
three by three grid, with an arbitrary choice of occupied neighbours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def Nine (S : Finset Sweep.Site → ℝ) (κ K : ℝ) : Prop :=
  ∀ w h : ℝ, 0 < w → 0 < h → w ≤ κ*h → h ≤ κ*w →
    ∀ b : ℤ → ℤ → Prop, ¬ b 0 0 →
      Arm.Buffer.price S (Grid.center w h) (Grid.cells w h b)
        (Grid.center (3*w) (3*h) \ (Grid.center w h ∪ Grid.cells w h b)) ≤ K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring
end
