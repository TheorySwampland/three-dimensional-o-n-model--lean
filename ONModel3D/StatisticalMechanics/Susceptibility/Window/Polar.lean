module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Budget
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Frame

/-! Applying the polarized path expansion to the two time hats gives the
one-mark and two-mark terms inside the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold
open Susceptibility.Torus (frame)

variable {N : ℕ+} {D A : ℝ} {L : Side} {n : ℕ} {H : Finset (Cube L)}
  {f : Cube L → ℝ} {φ : ZMod L.val → ℝ} (G : Torus.Data N D)

theorem polar_le (hB : Path.Budget (frame G L) f)
    (hn : 0 < n) (hL : 2*n ≤ L.val) (h : Band n A H φ) :
    (∑ d, Turn.polar (frame G L) f (mask (a n) d φ) (mask (c n) d φ)) / mass L.val n ≤
      88*A^2 * ((n : ℝ)^2 * (∑ x ∈ H, f x * (frame G L).m f x) +
        ∑ x ∈ H, ∑ y ∈ strip H n x, Path.cost (frame G L) f x y *
          (weight n (radius (y-x)))^2) := by
  exact (hB.polar_le (fun d => mask (a n) d φ) (fun d => mask (c n) d φ) (mass L.val n)
    (legWeight H n A) (pairWeight H n A) (result hn hL h)).trans_eq
    (weight_eq_sum H n A (fun x => f x * (frame G L).m f x) (Path.cost (frame G L) f))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
