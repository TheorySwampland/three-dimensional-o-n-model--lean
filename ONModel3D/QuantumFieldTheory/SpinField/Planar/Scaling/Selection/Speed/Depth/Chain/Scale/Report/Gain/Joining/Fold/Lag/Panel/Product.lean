module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.CellTime
import Mathlib.Tactic.Ring

/-! A common reference is unchanged when the insertion cutoff grows. The local test also agrees exactly after passage to the same panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Reference PowerSeries WordJet
open Meet.Reading (project)
open scoped Classical

variable {A : Type} {u : List Signal.Mark} {k h j v n : ℕ}
    (m : Fin 2 → A → ℝ)

theorem product_eq (hj : sites j u ⊆ box n) (hv : sites v u ⊆ box n) :
    product j u m ∘ project hj = product v u m ∘ project hv := by
  funext x
  rfl

theorem product_bound (hm : ∀ i x, |m i x| ≤ 1)
    (x : ↥(sites j u) → A) : |product j u m x| ≤ 1 := by
  rw [product,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hm _ _)

theorem sites_mono (hj : j ≤ v) : sites j u ⊆ sites v u :=
  union_subset_union (Critical.Cut.box_subset (Nat.pow_le_pow_left hj 2)) (Subset.refl _)

theorem normalized_bound {q q' : Direction} {C : ℝ}
    (hq : testNorm k 1 (q'-q) ≤ C) (hh : h ≤ k) (w : Direction) (a : ℝ) :
    |a * (coeff h (q*w) - coeff h (q'*w))| ≤ |a| * testNorm k 1 w * C := by
  rw [abs_mul,abs_sub_comm,← map_sub,← sub_mul,mul_assoc,mul_comm (testNorm k 1 w)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ ((map_mul_le_mul (testNorm k 1) (q'-q) w).trans
    (mul_le_mul_of_nonneg_right hq (apply_nonneg ..)))
  simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 hh ((q'-q)*w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
