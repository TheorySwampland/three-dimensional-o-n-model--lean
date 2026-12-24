module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Kernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Comparison of the series of open paths. A bound of the sources by a factor
which grows with the amplitudes passes to the paths, and a subgraph has fewer
paths than the full graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function MeasureTheory
open FixedCenter.Large.Wick

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {J J' : V → V → ℝ} {g g' : V → (V → ℝ) → ℝ} {f f' : (V → ℝ) → ℝ} {r : V → ℝ}

omit [Fintype V] in
theorem update_nonneg' (hr : ∀ x, 0 ≤ r x) {i : V} {t : ℝ} (ht : 0 ≤ t) (x : V) :
    0 ≤ update r i t x := by
  by_cases h : x = i
  · subst h
    simpa using ht
  · simpa [h] using hr x

omit [Fintype V] in
theorem sweep_le_mul {i : V} (hf : Continuous f) (hf' : Continuous f') (hr : 0 ≤ r i) {c : ℝ}
    (h : ∀ t ∈ Set.Icc 0 (r i), f' (update r i t) ≤ c * f (update r i t)) :
    sweep i f' r ≤ c * sweep i f r := by
  rw [sweep, sweep, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hr
    ((hf'.comp (continuous_line i r)).intervalIntegrable _ _)
    ((continuous_const.mul (hf.comp (continuous_line i r))).intervalIntegrable _ _) h

/-- A bound of the sources passes to the open paths. -/
theorem path_le_mul (hJ' : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y)
    (hg : ∀ i, Continuous (g i)) (hg' : ∀ i, Continuous (g' i)) (h0 : ∀ i r, 0 ≤ g i r)
    {ρ : (V → ℝ) → ℝ} (hρ0 : ∀ r, (∀ x, 0 ≤ r x) → 0 ≤ ρ r)
    (hρ : ∀ r, (∀ x, 0 ≤ r x) → ∀ i, ∀ t ∈ Set.Icc 0 (r i), ρ (update r i t) ≤ ρ r)
    (h : ∀ i r, (∀ x, 0 ≤ r x) → g' i r ≤ ρ r * g i r) (i : V) (hr : ∀ x, 0 ≤ r x) :
    path J' g' i r ≤ ρ r * path J g i r := by
  have hJ0 (x y) : 0 ≤ J x y := (hJ' x y).trans (hJ x y)
  have hw (n : ℕ) (i : V) (r : V → ℝ) : 0 ≤ walk J g n i r := by
    induction n generalizing i r with
    | zero => exact sweep_nonneg i (h0 i) r
    | succ n ih =>
      exact sweep_nonneg i (fun q => Finset.sum_nonneg fun x _ => mul_nonneg (hJ0 i x) (ih x q)) r
  have hstep (n : ℕ) (i : V) (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) :
      walk J' g' n i r ≤ ρ r * walk J g n i r := by
    induction n generalizing i r with
    | zero =>
      refine sweep_le_mul (hg i) (hg' i) (hr i) fun t ht => ?_
      have hu := update_nonneg' hr (i := i) ht.1
      exact (h i _ hu).trans (mul_le_mul_of_nonneg_right (hρ r hr i t ht) (h0 i _))
    | succ n ih =>
      refine sweep_le_mul
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_walk hg n x))
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_walk hg' n x))
        (hr i) fun t ht => ?_
      have hu := update_nonneg' hr (i := i) ht.1
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := (ih x _ hu).trans (mul_le_mul_of_nonneg_right (hρ r hr i t ht) (hw n x _))
      calc _ ≤ J' i x * (ρ r * walk J g n x (update r i t)) :=
            mul_le_mul_of_nonneg_left h1 (hJ' i x)
        _ ≤ J i x * (ρ r * walk J g n x (update r i t)) :=
            mul_le_mul_of_nonneg_right (hJ i x) (mul_nonneg (hρ0 r hr) (hw n x _))
        _ = _ := by
          simp only [Pi.mul_apply]
          ring
  rw [path, path, ← tsum_mul_left]
  exact (summable_walk hg' i r).tsum_le_tsum (fun n => hstep n i r hr)
    ((summable_walk hg i r).mul_left _)

/-- The open paths of a subgraph are among those of the graph. -/
theorem path_embed_le {K : W → W → ℝ} {G : W → (W → ℝ) → ℝ} (ι : V ↪ W)
    {e : (V → ℝ) → W → ℝ} (he : Continuous e) (hu : ∀ r i t, e (update r i t) = update (e r) (ι i) t)
    (hi : ∀ r i, e r (ι i) = r i) (hJ : ∀ x y, 0 ≤ J x y) (hK : ∀ x y, 0 ≤ K x y)
    (hJK : ∀ x y, J x y ≤ K (ι x) (ι y)) (hG : ∀ i, Continuous (G i)) (hG0 : ∀ i r, 0 ≤ G i r)
    (i : V) (hr : ∀ x, 0 ≤ r x) :
    path J (fun i r => G (ι i) (e r)) i r ≤ path K G (ι i) (e r) := by
  have hg (i : V) : Continuous fun r => G (ι i) (e r) := (hG _).comp he
  have hw (n : ℕ) (i : W) (r : W → ℝ) : 0 ≤ walk K G n i r := by
    induction n generalizing i r with
    | zero => exact sweep_nonneg i (hG0 i) r
    | succ n ih =>
      exact sweep_nonneg i (fun q => Finset.sum_nonneg fun x _ => mul_nonneg (hK i x) (ih x q)) r
  have hs (i : V) (r : V → ℝ) {φ : (V → ℝ) → ℝ} {ψ : (W → ℝ) → ℝ} (hφ : Continuous φ)
      (hψ : Continuous ψ) (hr : 0 ≤ r i)
      (h : ∀ t ∈ Set.Icc 0 (r i), φ (update r i t) ≤ ψ (e (update r i t))) :
      sweep i φ r ≤ sweep (ι i) ψ (e r) := by
    rw [sweep, sweep, hi]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr
      ((hφ.comp (continuous_line i r)).intervalIntegrable _ _)
      ((hψ.comp (continuous_line (ι i) (e r))).intervalIntegrable _ _) fun t ht => ?_) hr
    exact (h t ht).trans_eq (by rw [hu])
  have hstep (n : ℕ) (i : V) (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) :
      walk J (fun i r => G (ι i) (e r)) n i r ≤ walk K G n (ι i) (e r) := by
    induction n generalizing i r with
    | zero => exact hs i r (hg i) (hG _) (hr i) fun t _ => le_rfl
    | succ n ih =>
      refine hs i r (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_walk hg n x))
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_walk hG n x)) (hr i)
        fun t ht => ?_
      have hu' := update_nonneg' hr (i := i) ht.1
      let q := e (update r i t)
      calc _ ≤ ∑ x, K (ι i) (ι x) * walk K G n (ι x) q :=
            Finset.sum_le_sum fun x _ => mul_le_mul (hJK i x) (ih x _ hu')
              (by
                have h0 (n : ℕ) (i : V) (r : V → ℝ) :
                    0 ≤ walk J (fun i r => G (ι i) (e r)) n i r := by
                  induction n generalizing i r with
                  | zero => exact sweep_nonneg i (fun _ => hG0 _ _) r
                  | succ n ih => exact sweep_nonneg i (fun q => Finset.sum_nonneg fun x _ =>
                      mul_nonneg (hJ i x) (ih x q)) r
                exact h0 n x _) (hK _ _)
        _ = ∑ y ∈ Finset.univ.map ι, K (ι i) y * walk K G n y q := by rw [Finset.sum_map]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => mul_nonneg (hK _ _) (hw n y q)
  exact (summable_walk hg i r).tsum_le_tsum (fun n => hstep n i r hr) (summable_walk hG _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
