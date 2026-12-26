module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Product
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Bound

/-! Data used in crossing the prescribed interval of the second harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Set LeeYang PhaseDiagram Moderate
open Moderate.Pressure (Elementary)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

/-- Slope of the logarithmic barrier in the initial field. -/
def steep (N : ℕ+) (u : ℝ) : ℝ := 2 * (N : ℕ) ^ 2 * Real.sqrt (goal u)

/-- The regularity and smallness assumptions at fixed volume and scale. -/
structure Frame (β : ℝ) (a b c : Fin N) (k : ℕ) (u : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  basic : Elementary β a b c
  reach : ∀ s ∈ Icc 0 (u ^ (Q - 4)), u ^ Q ≤ level β a b k s 1
  start : level β a b k 0 (u ^ 375) ≤ u ^ 2 / 4
  rise : steep N u * (375 * |Real.log u|) ≤ u ^ 4 / 8
  gain : 4 * (N : ℕ) ^ 2 * goal u < u ^ 4 / 4 * u ^ 4
  weak : ∀ s ∈ Icc 0 (u ^ (Q - 4)), ∀ h ∈ Icc (u ^ 375) 1,
    h * level β a b k s h ≤ u ^ Q →
      mean (dyadicAction β a b k s h)
        (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) ≤ u ^ 4 / 32
  variance : ∀ s h, Window β a b k u s h →
    h * level β a b k s h * spread β a b c k s h ≤ goal u

namespace Frame

variable (w : Frame β a b c k u)
include w

theorem positive : 0 < goal u := Real.rpow_pos_of_pos w.pos _

theorem active (hs : s ∈ Icc 0 (u ^ (Q - 4))) (hh : h ∈ Icc (u ^ 375) 1)
    (hp : h * level β a b k s h ≤ u ^ Q)
    (hD : excess β a b c k s h ∈ Icc (u ^ 4 / 8) (u ^ 4)) :
    h * level β a b k s h * spread β a b c k s h ≤ goal u := by
  have hu := w.pos
  have hh0 := (pow_pos hu 375).trans_le hh.1
  have hm := w.basic.level_nonneg (k := k) hs.1 hh0
  have hA : u ^ 4 / 16 ≤ second β a b k s h := by
    have h1 := hD.1
    rw [Elementary.excess_split] at h1
    unfold second
    linarith only [h1, w.weak s hs h hh hp]
  have hA' : second β a b k s h ≤ excess β a b c k s h := by
    rw [Elementary.excess_split, second]
    apply le_add_of_nonneg_right
    have hq (j : Fin N) : Continuous (fun σ : Vertex (DyadicTorus k) → Spin N =>
        (σ (.inr 0)).val j ^ 2) := (Compare.continuous_coord _ j).pow 2
    rw [LayerBridge.Capacity.mean_sub _ (hq b) (hq c) (Moderate.Pressure.continuous_dyadic β a b k s h)]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (w.basic.hidden k s h hs.1 hh0))
  have hlow : u ^ 2 / 4 ≤ level β a b k s h := by
    apply le_of_sq_le_sq _ hm
    refine le_trans ?_ (hA.trans (w.basic.upper k s h hs.1 hh0))
    ring_nf
    exact le_rfl
  have htop : level β a b k s h ≤ u := by
    exact le_of_pow_le_pow_left₀ (by norm_num) hu.le
      ((w.basic.level_pow_le hs.1 hh0).trans hD.2)
  apply w.variance
  exact ⟨hu, w.small, hh.1, hh.2, hs.1, hs.2, hp.trans (by linarith [Real.rpow_pos_of_pos hu Q]),
    hlow, htop.trans (by linarith), hA, (hA'.trans hD.2).trans (by linarith [pow_pos hu 4])⟩

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
