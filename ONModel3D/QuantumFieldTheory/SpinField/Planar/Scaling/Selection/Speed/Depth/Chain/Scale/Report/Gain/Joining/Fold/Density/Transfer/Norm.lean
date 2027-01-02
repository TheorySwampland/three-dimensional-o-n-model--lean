module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late

/-! The cost of differentiating the moving coordinates multiplies the complete residual once, independently of the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer

open Finset PowerSeries WordJet
open scoped Classical

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] (b : Module.Basis I ℝ X)
variable {p₀ : Direction} {k : ℕ} {E H : ℝ}

theorem norm_le (hf : ∀ i, i ≤ k → |coeff i p₀| ≤ E) :
    testNorm k 1 p₀ ≤ (k+1:ℝ)*E := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] using
    sum_le_sum (s := range (k+1)) (fun i hi => hf i (mem_range_succ_iff.mp hi))

theorem pull_norm (R : FormalMultilinearSeries ℝ X X)
    (g : I → X → Direction) (hE : 0 ≤ E)
    (hp : ∀ i ≤ k, Lag.Panel.pullPrice b R i ≤ H)
    (hg : ∀ i z, ‖z‖ ≤ 1 → testNorm k 1 (g i z) ≤ E)
    {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    testNorm k 1 (Lag.pull b R g x y) ≤ (k+1:ℝ)*(H*E) := by
  refine norm_le fun n hn => ?_
  refine (Lag.Panel.pull_bound b R hE (f := g) ?_ hx hy).trans
    (mul_le_mul_of_nonneg_right (hp n hn) hE)
  intro i l hl z hz
  refine le_trans ?_ (hg i z hz)
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 (hl.trans hn) (g i z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
