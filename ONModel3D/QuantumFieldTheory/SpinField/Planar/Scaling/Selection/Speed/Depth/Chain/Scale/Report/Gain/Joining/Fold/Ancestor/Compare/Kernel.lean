module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Commutator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate the leading prediction with the original conditional kernel, retaining the signed higher-order correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {U V W : Ω → Direction}
    {k : ℕ} {A B R δ : ℝ}

theorem zero_conditional (p : Law Ω) (c : Ω → Y) (hW : ∀ x, constantCoeff (W x) = 1)
    (f : Ω → ℝ) (x : Ω) :
    constantCoeff (conditional p.mass c W (fun y => C (f y)) x) =
      ∑ y, kernel univ p.mass c x y * f y := by
  rw [innovation_eq p c hW,map_add,remainder_constant p c hW,add_zero,project_eq]
  simp only [map_sum,map_mul,constantCoeff_C]

variable {c : Ω → Y} {f : Ω → ℝ} {M : ℝ}

theorem kernel_conditional (hR : 0 < R) (hW : ∀ x, constantCoeff (W x) = 1)
    (hh : BoundedJet p k 4 B (conditional p.mass c W (fun y => C (f y))))
    (hd : ∀ j < k, p.mean (fun y => coeff j (U y) ^ 2) ≤ A)
    (hl : ∀ j < k, ∀ u : Ω → ℝ, (∀ y, |u y| ≤ 1) →
        |p.mean (fun y => u y * coeff j (U y))| ≤ δ)
    (hc : |coeff k (reading p U (centeredTest p c W (fun y => C (f y))))| ≤ M) :
    |p.mean (fun y => f y * coeff k (U y)) -
        p.mean (fun y => (∑ z, kernel univ p.mass c y z * f z) * coeff k (U y))| ≤
      M + loss k R δ A B := by
  have h := keep_leading hR hh hd hl
  simp only [zero_conditional p c hW f] at h
  have hf : coeff k (reading p U (fun y => C (f y))) =
      p.mean (fun y => f y * coeff k (U y)) := by
    rw [reading,coefficient_read p.mass U f k,Law.mean]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  unfold centeredTest at hc
  rw [reading_sub,map_sub,hf] at hc
  exact (abs_sub_le _ _ _).trans (add_le_add hc h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
