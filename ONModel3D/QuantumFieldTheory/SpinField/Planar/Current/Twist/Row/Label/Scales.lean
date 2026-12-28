module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Price

/-! The two-scale test on a physical finite graph. The remote
price is evaluated in the current temperature row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian.Bridge
open Diagonal (Local)
open Jump (tile total guide TwoLabel full tile_subset)

/-- All scale constants are chosen before the two external sites.
The lower radius is a divisor of the upper dyadic radius. -/
structure Scales (β : Band) (ξ : ℝ) (t : ℕ) where
  r : ℕ
  M : ℕ
  K : ℝ
  k : ℝ
  U : ℝ
  e : ℝ
  A : ℝ
  m : ℝ
  b : ℝ
  g : ℝ
  f : ℝ
  near : 1 ≤ r
  spaced : 12*r ≤ t
  divides : r ∣ t
  size : t ≤ M*r
  one : 1 ≤ K
  inner : 1 ≤ k
  time : 0 < U
  price : 0 < e
  pole : 0 < A
  outer_pos : 0 < m
  inner_pos : 0 < g
  charge : 0 < f
  density : Weak.level β t ^ 2 ≤ e * m
  drop : b / m ≤ tolerance K k A e ξ * (f / g)

variable {β : Band} {ξ : ℝ} {s t L : ℕ}
    {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {z : Site} {y : I}

namespace Scales

variable (a : Scales β ξ t)

def cost := constant a.K a.U a.M

theorem cost_pos : 0 < a.cost := by
  have hp := a.near.trans ((show a.r ≤ 12*a.r by omega).trans a.spaced)
  exact constant_pos a.one a.time (Nat.pos_of_mul_pos_right (hp.trans a.size))

/-- Only actual bridge moments and local background tests at two
radii are required on the depleted graph. -/
structure Data (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (z : Site) (y : I) (s L : ℕ) : Prop where
  large : ∃ B, Local G q (tile t z) P B a.K a.m a.b
  small : ∀ c, tile a.r c ⊆ tile t z → ∃ B, Local G q (tile a.r c) P B a.k a.g a.f
  clock : ∀ v ∈ box (3*s), L*t ≤ rad (v-z) →
    ξ * (tile t z).card * guide β z v ≤ total G q P (tile t z) v →
    second G q (tile t z) P y (P v) ≤ a.U * (tile t z).card * a.b *
      (diagonal G q (tile t z) P y (P v) +
        a.b / (((tile t z).card:ℝ) * a.m) * pairs G q (tile t z) P y (P v))

theorem labels (hξ : 0 < ξ) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hs : 6*t ≤ s) (hz : z ∈ box (2*s))
    (hu : full G q P β s) (ha : Anchor G q P β a.A a.b s t L)
    (hd : a.Data G q P z y s L) :
    TwoLabel G q P y (tile t z) β ξ a.cost z s L t := by
  obtain ⟨B,h⟩ := hd.large
  have ht : 1 ≤ t := a.near.trans ((show a.r ≤ 12*a.r by omega).trans a.spaced)
  refine two_label (in_band β.property) hξ hq hQ a.near a.spaced a.divides a.size h hd.small
    a.time (ordinary_pos a.price).le a.pole.le y hd.clock ?_ (ha z hz)
    (Label.small a.one a.inner a.pole a.price hξ a.inner_pos a.outer_pos a.charge a.drop)
  intro i hi w hw hw'
  exact ordinary_bound ht hu a.density (tile_subset hs hz hi) (tile_subset hs hz hw) hw'

end Scales

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
