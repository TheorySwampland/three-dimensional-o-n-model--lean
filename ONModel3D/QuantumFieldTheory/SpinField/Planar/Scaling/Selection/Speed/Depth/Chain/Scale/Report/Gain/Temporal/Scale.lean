module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rescaling a test on a larger starting box preserves the terminal comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Finset Reference
open Meet.Clipping (direct)
open Meet.Reading (record positive project)
open Meet.Taylor (loss)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b r N M s : ℕ} {U : Channel b A} {K : Channel (width r) A} {S V : Finset Site}
    {Q : ℕ → Letters A} {κ : ℝ}

private theorem iterate_const_mul (hκ : 0 < κ) (hq : ∀ i, Lower (Q i) κ)
    (h : S ⊆ V) (hU : U.support S ⊆ V) (f : (↥S → A) → ℝ) (c : ℝ) (t : ℕ) :
    Variation.iterate hκ hq h hU (fun x => c * f x) t =
      fun x => c * Variation.iterate hκ hq h hU f t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    change Variation.predict (positive (hq t) hκ) h hU
      (Variation.iterate hκ hq h hU (fun x => c * f x) t) y =
      c * Variation.predict (positive (hq t) hκ) h hU (Variation.iterate hκ hq h hU f t) y
    rw [ih]
    unfold Variation.predict
    exact Law.mean_const_mul _ _ _

theorem scale_direct (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (Q i) κ)
    (h : N ≤ M) (h' : M ≤ s) (f : Word A N → ℝ) (t : ℕ) (p q : Letters A) (c : ℝ) :
    direct (record p q (box s)) (Spatial.clipped hc hκ hq h' (fun w => c * f (Tree.extract h w)) t) =
      c * direct (record p q (box s)) (Spatial.clipped hc hκ hq (h.trans h') f t) := by
  let g := Spatial.clipped hc hκ hq (h.trans h') f t
  have hg : Spatial.clipped hc hκ hq h' (fun w => c * f (Tree.extract h w)) t = fun x => c * g x :=
    iterate_const_mul hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
      (Meet.Terminal.support hc s) (fun x => f (project (Critical.Cut.box_subset (h.trans h')) x)) c t
  calc
    _ = direct (record p q (box s)) (fun x => c * g x) := congrArg _ hg
    _ = _ := by
      change (∑ x, (entries p (box s) x - entries q (box s) x) * (c * g x)) =
        c * ∑ x, (entries p (box s) x - entries q (box s) x) * g x
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

theorem scale_cost (κ : ℝ) (J a N₀ s : ℕ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    d * Variation.cost κ J a (N₀ + 1) s d ≤ Variation.cost κ J a N₀ s d := by
  let z := loss κ (box s) * ((1 + (s : ℝ)) ^ a * d)
  have hp : d * d ^ (-((N₀ + 1 : ℕ) : ℝ)) = d ^ (-(N₀ : ℝ)) := calc
    _ = d ^ (1 : ℝ) * d ^ (-((N₀ + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add hd, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
  change d * (120 * z ^ 2 + 12 * d ^ (-((N₀ + 1 : ℕ) : ℝ)) * z ^ (2 * J)) ≤
    120 * z ^ 2 + 12 * d ^ (-(N₀ : ℝ)) * z ^ (2 * J)
  calc
    _ = d * (120 * z ^ 2) + 12 * (d * d ^ (-((N₀ + 1 : ℕ) : ℝ))) * z ^ (2 * J) := by ring
    _ ≤ _ := by
      rw [hp]
      exact add_le_add (mul_le_of_le_one_left (mul_nonneg (by norm_num) (sq_nonneg z)) hd') le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
