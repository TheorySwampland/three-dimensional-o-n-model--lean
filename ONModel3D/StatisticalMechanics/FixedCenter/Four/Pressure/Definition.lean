module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Statement

/-! Finite-volume variance target from center/sequence.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Filter LeeYang PhaseDiagram Moderate
open scoped Topology

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

def second (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) : ℝ :=
  mean (dyadicAction β a b k s h) fun σ =>
    (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2

structure Window (β : ℝ) (a b : Fin N) (k : ℕ) (u s h : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  field : u ^ 375 ≤ h
  upper : h ≤ 1
  plane : 0 ≤ s
  width : s ≤ u ^ (Q - 4)
  product : h * level β a b k s h ≤ 2 * u ^ Q
  low : u ^ 2 / 4 ≤ level β a b k s h
  high : level β a b k s h ≤ 2 * u
  lower : u ^ 4 / 16 ≤ second β a b k s h
  bound : second β a b k s h ≤ 2 * u ^ 4

theorem Window.hpos (w : Window β a b k u s h) : 0 < h :=
  (pow_pos w.pos 375).trans_le w.field

theorem Window.mpos (w : Window β a b k u s h) : 0 < level β a b k s h :=
  (div_pos (pow_pos w.pos 2) (by norm_num)).trans_le w.low

theorem Window.sle (w : Window β a b k u s h) : s ≤ 1 :=
  w.width.trans (Real.rpow_le_one w.pos.le w.small (by norm_num [Q]))

def goal (u : ℝ) := u ^ (8.0001 : ℝ)

def Variance (β : ℝ) (a b c : Fin N) : Prop :=
  ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Window β a b k u s h →
    h * level β a b k s h * spread β a b c k s h ≤ goal u

def Upper (β : ℝ) (a b c : Fin N) : Prop :=
  ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Window β a b k u s h →
    u ^ (1.6 : ℝ) ≤ level β a b k s h →
    h * level β a b k s h * spread β a b c k s h ≤ goal u

def Lower (β : ℝ) (a b c : Fin N) : Prop :=
  ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Window β a b k u s h →
    level β a b k s h ≤ u ^ (1.6 : ℝ) →
    h * level β a b k s h * spread β a b c k s h ≤ goal u

theorem variance_of_split (ha : Upper β a b c) (hb : Lower β a b c) :
    Variance β a b c := by
  filter_upwards [ha, hb] with u hu hu'
  filter_upwards [hu, hu'] with k hk hk' s h w
  exact (le_total _ _).elim (hk s h w) (hk' s h w)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
