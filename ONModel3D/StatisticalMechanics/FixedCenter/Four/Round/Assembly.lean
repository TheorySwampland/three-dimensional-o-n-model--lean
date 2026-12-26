module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Total
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Result

/-! Application to the tilted finite graph. Choose the schedule only
after locating the finite-volume magnetization in its power interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Moderate Scan Precise Stage Filter PhaseDiagram
open scoped Topology

variable {N : ℕ+} {a b c : Fin N} {β : ℝ}

theorem lower_of_bounds (hN : 8 ≤ N.val) (hβ : 0 < β)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (cost : ∃ C : ℝ, 0 < C ∧ ∀ {R k : ℕ} {u s h : ℝ}, Pressure.Window β a b k u s h →
      ∀ P : Plan (DyadicTorus k) (R+1), P.Valid →
        h * level β a b k s h * spread β a b c k s h ≤
        C * level β a b k s h * expense hab (dyadicAction β a b k s h) P c h)
    (moments : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ {R : ℕ} (P : Plan (DyadicTorus k) R), P.Valid → ∀ j v, u ^ 10 ≤ v → v ≤ 1 →
        intensity hab (dyadicAction β a b k s h) P j ≤ v →
        Sweep.Bounds hab (dyadicAction β a b k s h) P j c (level β a b k s h) u v) :
    Pressure.Lower β a b c := by
  obtain ⟨C, hC, bound⟩ := cost
  filter_upwards [eventually_bound C, moments, Detail.tail hN hβ hab] with u hu hm hd
  filter_upwards [hm, hd] with k hm hd s h w hM
  obtain ⟨α, hα, hl, hh⟩ := w.lower_range hM
  have g : Band u α (level β a b k s h) h := ⟨hu.1, hα, hl, hh, w.hpos, w.product⟩
  let H := dyadicAction β a b k s h
  let P := plan (DyadicTorus k) u α
  have hv : P.Valid := g.valid _
  have ho (j : Index) : Observation hab H P j c :=
    ⟨Variance.continuous_dyadic _ _ _ _ _ _, hv, Scan.bounds hβ hab hac hbc w P j⟩
  have ht (he : 1.72 ≤ α) : Rare hab H (u^(8.8+2*α)) (u^(4.01 : ℝ)) (u^(2*α-3.36)) :=
    hd s h w α ⟨he, hα.2⟩ (hh.trans (by linarith only [w.mpos, hh]))
  let B : Input N (DyadicTorus k) :=
    ⟨a, b, c, hab, H, u, α, level β a b k s h, h, g, ho, hm s h w P hv, ht⟩
  refine (bound w P hv).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left B.expense_le hC.le).trans hu.2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
