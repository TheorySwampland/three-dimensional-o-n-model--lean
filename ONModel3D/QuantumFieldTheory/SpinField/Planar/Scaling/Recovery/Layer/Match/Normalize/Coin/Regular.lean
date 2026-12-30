module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Control
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The private sine mixture preserves the probability floor. Its first
derivative is globally Lipschitz for each fixed choice of coins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open UniqueCFT.Report (Law)
open Recovery.Letter
open Recovery.Letter.Harmonic (rule trial estimate)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {T : (I → ℝ) → Law A} {s c : ℝ}

theorem lower (h : ∀ x a, c ≤ (T x).mass a) (n : ℕ) (s : ℝ) (x : I → ℝ) (a : A) :
    c ≤ (rule T n s x).mass a :=
  (trial n s x).bind_lower (fun y => T (estimate s y)) (fun _ => h _) a

theorem smooth (T : (I → ℝ) → Law A) (n : ℕ) (hs : 0 < s) :
    ∃ B ≥ (0:ℝ), ∀ a, Noise.Control (fun x => (rule T n s x).mass a) B := by
  obtain ⟨B,hB,hb⟩ := (Harmonic.through T n s).bounds (fun _ => hs) (Harmonic.analytic T n s) 2
  refine ⟨B,hB.le,fun a => ⟨hB.le,fun x => (Harmonic.analytic T n s a x).differentiableAt,?_⟩⟩
  let f (u : I → ℝ) := (rule T n s u).mass a
  have h₂ : ContDiff ℝ 2 f := AnalyticOnNhd.contDiff (fun x _ => Harmonic.analytic T n s a x)
  have hd := (h₂.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h (x : I → ℝ) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ := (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ 2 f x‖ := norm_iteratedFDeriv_fderiv
      _ ≤ B := hb a x
  exact fun x y => (convex_univ (𝕜 := ℝ) (E := I → ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => h z) (Set.mem_univ y) (Set.mem_univ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
