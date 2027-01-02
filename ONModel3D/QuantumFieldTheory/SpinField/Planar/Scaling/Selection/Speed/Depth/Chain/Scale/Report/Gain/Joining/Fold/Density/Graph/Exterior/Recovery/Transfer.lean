module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Uniqueness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Reading
import Mathlib.Tactic.Abel

/-! Transfer order estimates to finer clusters and replace a projected history by another representative with the same coefficients. Each tested order uses only finitely many earlier ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

variable {g₀ : Filter ℕ} {A B : ℕ → Row X E} {u z J : ℕ → Signal X D E}
    {H : E →L[ℝ] E}

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Order.refine_filter (h : Order l w γ m f) (hl : g₀ ≤ l) : Order g₀ w γ m f := by
  intro i
  obtain ⟨C,hC,h⟩ := h i
  exact ⟨C,hC,h.filter_mono hl⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Negligible.refine_filter (h : Negligible l w γ f) (hl : g₀ ≤ l) :
    Negligible g₀ w γ f := fun m => (h m).refine_filter hl

omit [NormedAddCommGroup X] [NormedAddCommGroup D] [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem full_congr (A : ℕ → Row X E) (he : ∀ j, ∀ᶠ s in l, u j s = z j s)
    (n : ℕ) : ∀ᶠ s in l, full A u n s = full A z n s := by
  filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr
    fun i _ => he (n-i)] with s hs
  rw [full,full,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  funext x y
  exact congrArg (fun a => A i s x (a x y)) (hs i hi)

omit [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem full_error (hg : ∀ i, 0 < γ i) (hA : ∀ i, Pays l γ (A i))
    (he : ∀ n, Negligible l w γ (u n-z n)) (n : ℕ) :
    Negligible l w γ (full A u n - full A z n) := by
  intro m
  rw [full,full,← Finset.sum_sub_distrib]
  refine Order.sum _ hg fun i _ => ?_
  have h := (hA i).preserve (he (n-i) m)
  exact h.replace (Eventually.of_forall fun s =>
    funext fun x => funext fun y => map_sub (A i s x) _ _)

omit [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem residual_change (hg : ∀ i, 0 < γ i) (hA : ∀ i, Pays l γ (A i))
    (hB : ∀ i, Pays l γ (B i))
    (he : ∀ n, Negligible l w γ (u n-z n))
    (hz : ∀ n, Negligible l w γ (residual H A B z J n)) (n : ℕ) :
    Negligible l w γ (residual H A B u J n) := by
  let y := fun u : ℕ → Signal X D E => fun s x t j => H (u n s x t j)
  have hp : Negligible l w γ (y u - y z) := by
    intro m i
    obtain ⟨C,hC,h⟩ := he n m i
    refine ⟨‖H‖*C,mul_nonneg (norm_nonneg H) hC,?_⟩
    filter_upwards [h] with s hs x hx t ht j
    change weight (γ i) j * ‖H (u n s x t j) - H (z n s x t j)‖ ≤ _
    rw [← map_sub,mul_assoc ‖H‖]
    refine (mul_le_mul_of_nonneg_left (H.le_opNorm _) (weight_pos (hg i) j).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs x hx t ht j) (norm_nonneg H)
  have h₁ := (hz n).add ((hp.sub (full_error hg hA he n) hg).add (full_error hg hB he n) hg) hg
  refine fun m => (h₁ m).replace (Eventually.of_forall fun s => ?_)
  change (y z - full A z n + full B z n - J n +
    (y u - y z - (full A u n-full A z n)+(full B u n-full B z n))) s =
      (y u - full A u n + full B u n - J n) s
  exact congrFun (show y z - full A z n + full B z n - J n +
    (y u - y z - (full A u n-full A z n)+(full B u n-full B z n)) =
      y u - full A u n + full B u n - J n by abel) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
