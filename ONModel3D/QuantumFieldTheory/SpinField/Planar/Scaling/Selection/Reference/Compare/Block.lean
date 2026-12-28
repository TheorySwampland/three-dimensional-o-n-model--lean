module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row
import Mathlib.Tactic.Positivity

/-! Pass to moving arguments in each triangular block of the nonlinear source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Asymptotics Filter Meet FormalMultilinearSeries
open scoped Topology

variable {ι E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ} {p : ι → FormalMultilinearSeries ℝ X E}
    {q : ι → FormalMultilinearSeries ℝ E F}

/-- Pointwise convergence at fixed tuples suffices on moving inputs
because each degree has a bounded multilinear norm. -/
theorem moving_to {y : F} {z : ι → Fin k → E} {x : Fin k → E} (hq : BoundedCoeff l q)
    (hy : Tendsto (fun s => q s k x) l (𝓝 y)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun s => q s k (z s)) l (𝓝 y) := by
  obtain ⟨C,hC,hb⟩ := (hq k).exists_pos
  have ho : (fun s => q s k (z s) - q s k x) =O[l] fun s => z s - x := by
    apply IsBigO.of_bound (C * k * (‖x‖+1)^(k-1))
    filter_upwards [hb.bound,hz.norm.eventually_le_const (lt_add_one ‖x‖)] with s hs hu
    rw [norm_one,mul_one] at hs
    refine ((q s k).norm_image_sub_le (z s) x).trans ?_
    rw [Fintype.card_fin]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
      (pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _))
        (max_le hu (lt_add_one _).le) _) (by positivity) (by positivity)
  have hm := (ho.trans_tendsto (by simpa using hz.sub_const x)).add hy
  simpa using hm

theorem moving {z : ι → Fin k → E} {x : Fin k → E} (hq : BoundedCoeff l q)
    (ht : ∀ v, ∃ y, Tendsto (fun s => q s k v) l (𝓝 y)) (hz : Tendsto z l (𝓝 x)) :
    ∃ y, Tendsto (fun s => q s k (z s)) l (𝓝 y) := by
  obtain ⟨y,hy⟩ := ht x
  exact ⟨y,moving_to hq hy hz⟩

theorem block (hq : BoundedCoeff l q)
    (ht : ∀ n v, ∃ y, Tendsto (fun s => q s n v) l (𝓝 y)) (h₁ : ∀ s, q s 1 = 0)
    (hp : ∀ d < k, ∀ w, ∃ y, Tendsto (fun s => p s d w) l (𝓝 y))
    (c : Composition k) (v : Fin k → X) :
    ∃ y, Tendsto (fun s => (q s).compAlongComposition (p s) c v) l (𝓝 y) := by
  simp only [compAlongComposition_apply]
  by_cases hc : c.length = 1
  · have hz (s : ι) : q s c.length = 0 := by rw [hc,h₁]
    simp only [hz,_root_.zero_apply]
    exact ⟨0,tendsto_const_nhds⟩
  have hl (j) : c.blocksFun j < k := by
    have hn : 0 < k := lt_of_lt_of_le (zero_lt_one.trans_le (c.one_le_blocksFun j))
      (c.blocksFun_le j)
    exact (Composition.ne_single_iff hn).mp
      (fun he => hc ((Composition.eq_single_iff_length hn).mp he)) j
  choose w hw using fun j => hp _ (hl j) (v ∘ c.embedding j)
  exact moving hq (ht c.length) (x := w) (tendsto_pi_nhds.mpr hw)

theorem composed (hq : BoundedCoeff l q)
    (ht : ∀ n v, ∃ y, Tendsto (fun s => q s n v) l (𝓝 y)) (h₁ : ∀ s, q s 1 = 0)
    (hp : ∀ d < k, ∀ w, ∃ y, Tendsto (fun s => p s d w) l (𝓝 y))
    (v : Fin k → X) :
    ∃ y, Tendsto (fun s => (q s).comp (p s) k v) l (𝓝 y) := by
  choose w hw using fun c => block hq ht h₁ hp c v
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply]
  exact ⟨∑ c, w c,tendsto_finsetSum _ fun c _ => hw c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
