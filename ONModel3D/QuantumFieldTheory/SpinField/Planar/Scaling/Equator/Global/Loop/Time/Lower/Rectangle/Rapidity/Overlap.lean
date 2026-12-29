module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Row
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith

/-! Smallness on the positive lattice grid propagates to compact
subsets of the overlap of the two ordered tubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Filter Set Metric
open scoped Topology

def shared (s : ℝ) (z w : ℂ) : Prop :=
  s * |w.im| < z.re ∧ s * |z.im| < w.re

private def tube (s l r : ℝ) : Set ℂ := {z | l < z.re ∧ s * |z.im| < r}

private theorem tube_open (s l r : ℝ) : IsOpen (tube s l r) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_im.abs) continuous_const)

private theorem tube_convex {s : ℝ} (hs : 0 < s) (l r : ℝ) : Convex ℝ (tube s l r) := by
  have ht : tube s l r = {z : ℂ | l < z.re} ∩
      ({z : ℂ | -(r / s) < z.im} ∩ {z : ℂ | z.im < r / s}) := by
    ext z
    change (l < z.re ∧ s * |z.im| < r) ↔
      (l < z.re ∧ -(r / s) < z.im ∧ z.im < r / s)
    rw [mul_comm s, ← lt_div_iff₀ hs, abs_lt]
  rw [ht]
  exact (convex_halfSpace_re_gt l).inter
    ((convex_halfSpace_im_gt (-(r / s))).inter (convex_halfSpace_im_lt (r / s)))

private def tubeRow {s : ℝ} (hs : 0 < s) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (K : Set ℂ) (hK : IsCompact K) (hi : K ⊆ tube s l r) : Row where
  origin := ((⌈l⌉₊ + 1 : ℕ) : ℝ)
  width := 1
  pos := one_pos
  domain := tube s l r
  open_domain := tube_open s l r
  connected := (tube_convex hs l r).isPreconnected
  line := by
    intro x hx _
    have h : l < ((⌈l⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil l).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    simp only [tube, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, abs_zero, mul_zero]
    exact ⟨h.trans (lt_add_of_pos_right _ hx), hr⟩
  target := K
  compact := hK
  inside := hi

private theorem sample_on_grid (X : Row) {a N : ℕ} (hX : X.origin = (a : ℝ))
    (ha : 1 ≤ a) (hN : 0 < N) {z : ℂ} (hz : X.sample (N : ℝ) z) :
    ∃ m : ℕ, N ≤ m ∧ z = (m : ℂ) / (N : ℂ) := by
  obtain ⟨j, _, _, rfl⟩ := hz
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨a * N + j, ?_, ?_⟩
  · exact ((Nat.one_mul N).symm.le.trans (Nat.mul_le_mul_right N ha)).trans (Nat.le_add_right _ _)
  · simp only [hX, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv,
      Nat.cast_add, Nat.cast_mul]
    rw [add_div, mul_div_cancel_right₀ _ hN', div_eq_mul_inv]

theorem overlap {s δ : ℝ} {K : Set (ℂ × ℂ)} (hs : 0 < s) (hδ : 0 < δ)
    (hk : IsCompact K) (hku : ∀ p ∈ K, shared s p.1 p.2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℂ → ℂ → ℂ,
      (∀ w, Differentiable ℂ (fun z => f z w)) → (∀ z, Differentiable ℂ (f z)) →
      (∀ z w, shared s z w → ‖f z w‖ ≤ 2) →
      (∀ m n : ℕ, N ≤ m → N ≤ n →
        ‖f ((m : ℂ) / (N : ℂ)) ((n : ℂ) / (N : ℂ))‖ ≤ Real.exp (-δ * (N : ℝ))) →
      ∀ p ∈ K, ‖f p.1 p.2‖ ≤ Real.exp (-γ * (N : ℝ)) := by
  let Good (S : Set (ℂ × ℂ)) : Prop :=
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℂ → ℂ → ℂ,
      (∀ w, Differentiable ℂ (fun z => f z w)) → (∀ z, Differentiable ℂ (f z)) →
      (∀ z w, shared s z w → ‖f z w‖ ≤ 2) →
      (∀ m n : ℕ, N ≤ m → N ≤ n →
        ‖f ((m : ℂ) / (N : ℂ)) ((n : ℂ) / (N : ℂ))‖ ≤ Real.exp (-δ * (N : ℝ))) →
      ∀ p ∈ S, ‖f p.1 p.2‖ ≤ Real.exp (-γ * (N : ℝ))
  change Good K
  apply hk.induction_on (p := Good)
  · exact ⟨1, one_pos, .of_forall fun _ _ _ _ _ _ _ hp => False.elim hp⟩
  · intro S T hST hT
    obtain ⟨γ, hγ, h⟩ := hT
    exact ⟨γ, hγ, h.mono fun _ hN f hd he hb hf p hp => hN f hd he hb hf p (hST hp)⟩
  · intro S T hS hT
    obtain ⟨γ, hγ, h₁⟩ := hS
    obtain ⟨η, hη, h₂⟩ := hT
    refine ⟨min γ η, lt_min hγ hη, ?_⟩
    filter_upwards [h₁, h₂] with N hN₁ hN₂ f hd he hb hf p hp
    rcases hp with hp | hp
    · exact (hN₁ f hd he hb hf p hp).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left γ η)) (Nat.cast_nonneg N)))
    · exact (hN₂ f hd he hb hf p hp).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right γ η)) (Nat.cast_nonneg N)))
  · intro p hp
    obtain ⟨l, hl₁, hl₂⟩ := exists_between (hku p hp).1
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (hku p hp).2
    have hl : 0 < l := (mul_nonneg hs.le (abs_nonneg _)).trans_lt hl₁
    have hr : 0 < r := (mul_nonneg hs.le (abs_nonneg _)).trans_lt hr₁
    obtain ⟨α, hα, hx⟩ := Metric.isOpen_iff.mp (tube_open s l r) p.1 ⟨hl₂, hr₁⟩
    obtain ⟨β, hβ, hy⟩ := Metric.isOpen_iff.mp (tube_open s r l) p.2 ⟨hr₂, hl₁⟩
    let X := tubeRow hs l hr (closedBall p.1 (α / 2)) (isCompact_closedBall _ _)
      ((closedBall_subset_ball (half_lt_self hα)).trans hx)
    let Y := tubeRow hs r hl (closedBall p.2 (β / 2)) (isCompact_closedBall _ _)
      ((closedBall_subset_ball (half_lt_self hβ)).trans hy)
    refine ⟨X.target ×ˢ Y.target, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · exact mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_self (half_pos hα), mem_ball_self (half_pos hβ)⟩)
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    obtain ⟨γ, hγ, hpair⟩ := X.pair Y hδ
    refine ⟨γ, hγ, ?_⟩
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hcast.eventually hpair, eventually_gt_atTop (0 : ℕ)] with N hN hpos f hd he hb hf q hq
    refine hN f hd he (fun z hz w hw => hb z w ⟨hw.2.trans hz.1, hz.2.trans hw.1⟩) ?_
      q.1 hq.1 q.2 hq.2
    intro z hz w hw
    obtain ⟨m, hm, rfl⟩ := sample_on_grid X (a := ⌈l⌉₊ + 1) rfl (Nat.succ_pos _) hpos hz
    obtain ⟨n, hn, rfl⟩ := sample_on_grid Y (a := ⌈r⌉₊ + 1) rfl (Nat.succ_pos _) hpos hw
    exact hf m n hm hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
