module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.AnyOrder

/-! The actual displacement comes from the zeroth coefficient of the
translated step. Higher order evaluations at that displacement differ
by at most a quadratic speed error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Meet Series
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
  {φ ψ g : Family ℕ X E} {u : Family ℕ X X} {x : ℕ → E}

theorem Step.advance (h : Step l w φ u g) (hp : BoundedCoeff l φ) (h₀ : ∀ i, φ i 0 = 0)
    (he : ψ =ᶠ[l] φ) (hg : ∀ᶠ n in l, origin (g n) = x (n+1) - x n)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ n, 0 ≤ w n)
    (hy : (fun n => origin (u n)) =O[l] w) (k : ℕ) :
    (fun n => jet ψ (k+1) (fun i => origin (u i)) n - (x (n+1) - x n)) =O[l]
      error (fun n => origin (u n)) (fun n => w n + w (n+1)) (k+1) 2 := by
  let y := fun i => origin (u i)
  have ht : Tendsto (fun s : ℕ => (s,(0:X))) l (l ×ˢ ⊤) := tendsto_id.prodMk tendsto_top
  obtain ⟨n, hnk, hb⟩ := ((eventually_ge_atTop k).and
    (h (fun _ => 0) tendsto_const_nhds 0 2)).exists
  have hc : (fun i => origin (g i) - jet φ (n+1) y i) =O[l] fun i => w i ^ 2 := by
    have hu (i : ℕ) : (φ i).partialSum (n+1+1) 0 = 0 := by
      rw [partialSum_zero, origin, h₀]
      rfl
    simpa only [Function.comp_def, translated, jet_eq_sum, Nat.zero_add, Finset.sum_range_one,
      term, Function.comp_apply, zero_add, hu, sub_zero, error, norm_zero, pow_one] using!
      hb.comp_tendsto ht
  have hz := hy.trans_tendsto hw
  have hr := (hp.tail hz (Nat.succ_le_succ hnk)).trans
    ((norm_power hz (show 2 ≤ k+1+1 by omega)).trans (hy.norm_left.pow 2))
  have hm : (fun i => jet ψ (k+1) y i - (x (i+1) - x i)) =O[l] fun i => w i ^ 2 := by
    refine (hc.add hr).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [he, hg] with i h₁ h₂
    rw [sub_add_sub_cancel, neg_sub, h₂, jet, jet, h₁]
  apply hm.trans
  apply IsBigO.of_norm_le
  intro i
  rw [Real.norm_of_nonneg (sq_nonneg _), error]
  exact (pow_le_pow_left₀ (hn i) (le_add_of_nonneg_right (hn _)) 2).trans
    (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
