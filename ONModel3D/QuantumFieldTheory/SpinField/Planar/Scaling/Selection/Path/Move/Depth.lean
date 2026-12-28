module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Estimate
import Mathlib.Tactic.Positivity

/-! Keep the target degree fixed while changing the source degree and
the depth. An exponential reserve is needed only on finitely many
coefficients at a time. The cost in the coarse estimate is independent
of the source degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {R i j m B : ℕ}

theorem change_bound (l : Filter ι) (p : Family ι X E) (k n : ℕ) :
    (fun s => (p s).changeOriginSeries k n) =O[l] fun s => p s (k+n) := by
  refine IsBigO.fun_sum (s := univ) (A := fun T : {T : Finset (Fin (k+n)) // T.card = n} =>
    fun s => (p s).changeOriginSeriesTerm k n T T.property) ?_
  exact fun T _ => isBigO_of_le _ fun s =>
    ((p s).norm_changeOriginSeriesTerm k n T T.property).le

theorem change_sub (p q : FormalMultilinearSeries ℝ X E) (k : ℕ) :
    (p-q).changeOriginSeries k = p.changeOriginSeries k - q.changeOriginSeries k := by
  funext n
  simp only [FormalMultilinearSeries.changeOriginSeries, FormalMultilinearSeries.sub_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ext u v
  rfl

theorem coarse_change (hp : Coarse l a B p) (ha : ∀ᶠ s in l, 0 ≤ a s) (k : ℕ) :
    Coarse l a B (fun s => (p s).changeOriginSeries k) := by
  intro n
  obtain ⟨C,hC,hb⟩ := hp (k+n)
  obtain ⟨D,hD,hd⟩ := (change_bound l p k n).exists_pos
  refine ⟨D*C, mul_pos hD hC, ?_⟩
  filter_upwards [ha,hb,hd.bound] with s hs hc he
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg hs B)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hc hD.le))

theorem coarse_tail (hp : Coarse l a B p)
    (ha : ∀ᶠ s in l, ‖x s‖ ≤ a s ∧ a s ≤ 1)
    (hi : i ≤ j) (hj : B+R ≤ j-i+1) (hm : j ≤ m) :
    (fun s => rebase p x m s i - rebase p x j s i) =O[l] fun s => a s ^ R := by
  have hn := ha.mono fun _ hs => (norm_nonneg _).trans hs.1
  simp only [rebase, show j+1-i = j-i+1 by omega, show m+1-i = m-i+1 by omega]
  exact (coarse_change hp hn i).tail ha hj (Nat.sub_le_sub_right hm i)

theorem rebase_difference (hx : Tendsto x l (𝓝 0)) (hi : i ≤ j)
    (he : ∀ n ∈ range (j+1), (fun s => p s n - q s n) =O[l] a) :
    (fun s => rebase p x j s i - rebase q x j s i) =O[l] a := by
  simp only [rebase, show j+1-i = j-i+1 by omega]
  refine jet_of_coeff (p := fun s => (p s).changeOriginSeries i)
    (q := fun s => (q s).changeOriginSeries i) hx ?_
  intro n hn
  have hn' := mem_range.mp hn
  have hh := (change_bound l (p-q) i n).trans
    (he (i+n) (mem_range.mpr (by omega)))
  simpa only [Pi.sub_apply, change_sub, FormalMultilinearSeries.sub_apply] using hh

theorem bounded_restriction {P : ι → E →L[ℝ] E}
    (hp : BoundedCoeff l p) (hP : P =O[l] fun _ => (1:ℝ)) :
    BoundedCoeff l (restrict P p) := by
  intro k
  refine (IsBigO.of_norm_le fun s => (P s).norm_compContinuousMultilinearMap_le (p s k)).trans ?_
  simpa only [one_mul] using hP.norm_left.mul (hp k).norm_left

theorem bounded_tail (hp : BoundedCoeff l p)
    (ha : ∀ᶠ s in l, ‖x s‖ ≤ a s ∧ a s ≤ 1)
    (hi : i ≤ j) (hj : R ≤ j-i+1) (hm : j ≤ m) :
    (fun s => rebase p x m s i - rebase p x j s i) =O[l] fun s => a s ^ R := by
  have hh : Coarse l a 0 p := by
    intro k
    obtain ⟨C,hc,hk⟩ := (hp k).exists_pos
    exact ⟨C,hc,hk.bound.mono fun s hs => by simpa only [pow_zero,mul_one,norm_one] using hs⟩
  exact coarse_tail hh ha hi (by simpa only [zero_add] using hj) hm

theorem direction_bound {f g : ι → X [×i]→L[ℝ] E}
    (h : (fun s => f s - g s) =O[l] a) :
    (fun z : ι × X => f z.1 (fun _ => direction z) - g z.1 (fun _ => direction z))
      =O[l ×ˢ ⊤] fun z => a z.1 :=
  Secant.diagonal_bound (h.comp_tendsto tendsto_fst) norm_direction

variable {Z W : ι → E} {C C' : ℕ → ι → E →L[ℝ] E}
    {P Q : ℕ → ℕ → Family ι X E}

theorem actual_depth (hp : Depth l a p Z C P) (hq : Depth l a q W C' Q)
    (hx : Tendsto x l (𝓝 0)) (ha : ∀ᶠ s in l, ‖x s‖ ≤ a s ∧ a s ≤ 1)
    (i R : ℕ) :
    ∀ᶠ B in atTop, ∀ᶠ D in atTop, ∀ᶠ m in atTop,
      ((fun s => q s i - Q B D s i) =O[l] fun s => a s ^ R) ∧
      ((fun s => rebase (P B D) x m s i - rebase p x m s i) =O[l] fun s => a s ^ R) := by
  let k := i + R
  have h₀ := (eventually_all_finset (range (k+1))).mpr fun n _ => hp.exterior n R
  filter_upwards [h₀, hq.exterior i R] with B he he'
  obtain ⟨c, hc⟩ := hp.coarse B
  let j := k + c
  have h₁ := (eventually_all_finset (range (j+1))).mpr fun n _ => hp.refine B n R
  filter_upwards [hc, h₁, hq.refine B i R] with D hd hr hr'
  filter_upwards [eventually_ge_atTop j] with m hm
  have hi : i ≤ k := Nat.le_add_right _ _
  have hk : k ≤ j := Nat.le_add_right _ _
  have hj : c + R ≤ j - i + 1 := by unfold j k; omega
  have hn : R ≤ k - i + 1 := by unfold k; omega
  have h₂ := coarse_tail hd ha (hi.trans hk) hj hm
  have h₃ := rebase_difference (p := P B D) (q := restrict (C B) p) hx (hi.trans hk) hr
  have h₄ := bounded_tail (bounded_restriction hp.bounded (hp.continuous B)) ha hi hn hk
  have h₅ := rebase_difference (p := restrict (C B) p) (q := p) hx hi he
  have h₆ := bounded_tail hp.bounded ha hi hn (hk.trans hm)
  refine ⟨(hr'.add he').neg_left.congr_left fun _ => ?_,
    ((((h₂.add h₃).add h₄).add h₅).sub h₆).congr_left fun _ => ?_⟩
  · rw [sub_add_sub_cancel, neg_sub]
  rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel, sub_sub_sub_cancel_right]

/-- The comparison only on the common finite graph and depth. Neither
order of approximation needs to be uniform in the truncation order
of the other endpoint. -/
def Common (l : Filter ι) (a : ι → ℝ) (x : ι → X)
    (P Q : ℕ → ℕ → Family ι X E) : Prop :=
  ∀ k R : ℕ, ∀ᶠ B in atTop, ∀ᶠ D in atTop, ∀ᶠ m in atTop,
    (fun z : ι × X => term (Q B D ∘ Prod.fst) k direction z -
      term (rebase (P B D) x m ∘ Prod.fst) k direction z)
      =O[l ×ˢ ⊤] fun z => a z.1 ^ R

theorem of_depth (hp : Depth l a p Z C P) (hq : Depth l a q W C' Q)
    (ha : PositiveScale l a) (hx : ∀ᶠ s in l, ‖x s‖ ≤ a s)
    (he : Common l a x P Q) : Translates l a x p q := by
  have hx' : Tendsto x l (𝓝 0) :=
    (IsBigO.of_norm_eventuallyLE hx).trans_tendsto ha.zero
  refine Translates.of_normalized fun i R => ?_
  have hd := actual_depth hp hq hx' (hx.and (ha.zero.eventually_le_const zero_lt_one)) i R
  obtain ⟨B, hb, hb'⟩ := (hd.and (he i R)).exists
  obtain ⟨D, hD, hD'⟩ := (hb.and hb').exists
  filter_upwards [hD, hD'] with m hm hu
  have h₁ := direction_bound (f := fun s => q s i) (g := fun s => Q B D s i) hm.1
  have h₂ := direction_bound (f := fun s => rebase (P B D) x m s i)
    (g := fun s => rebase p x m s i) hm.2
  refine ((h₁.add hu).add h₂).congr_left fun z => ?_
  simp only [term, Function.comp_apply, sub_add_sub_cancel]

/-- Start with raw tables and finite-depth predictions on each side. -/
theorem of_estimates (hp : Estimate l a p Z C P) (hq : Estimate l a q W C' Q)
    (ha : PositiveScale l a) (hx : ∀ᶠ s in l, ‖x s‖ ≤ a s)
    (he : Common l a x P Q) : Translates l a x p q :=
  of_depth (hp.depth_bounds ha) (hq.depth_bounds ha) ha hx he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
