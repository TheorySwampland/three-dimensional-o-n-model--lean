module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse.Average

/-! First make the two nearby positive labels negligible at an
intermediate scale. Then shrink the ball containing the two marks.
The second scale may depend on the target accuracy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward

open Filter NonGaussian Scaling.Record StatisticalMechanics.PhaseDiagram
open NonGaussian.Qualification (amplitude)
open Current.Twist.Row.Aperture.Saving (Cell forward ball mean)
open scoped ENNReal

variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {M : ℝ}

theorem estimate (hb : Bounds) (h : Plateau γ u M) (hM : 0 < M)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(u n-q)/2 →
      x.val ∈ Contact.region V (u n) → y.val ∈ Contact.region V (u n) →
        mean (XY.freeState (γ n)) V N (u n) x.val y.val (forward (Clock.graph (row h n) N)
          (ball x.val ((2:ℝ)^(u n-q))) x y) ≤
        ENNReal.ofReal (ε * amplitude (XY.freeState (γ n)) (2^(u n))^2) := by
  obtain ⟨d,hd,hr⟩ := source hb h hM V
  obtain ⟨C,hC,hc⟩ := pair_bound hb V.L
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  intro ε he
  have hs := split_bound hb (by positivity : 0 < V.a/4)
    (V.A+V.a/2+1) (by positivity : 0 < ε*d^2/(60*C^2))
  obtain ⟨k,hk,hs'⟩ := ((eventually_ge_atTop (V.L+1)).and hs).exists
  filter_upwards [eventually_ge_atTop k,hr k] with q hq hr'
  filter_upwards [h.large.eventually (eventually_ge_atTop k),hr',h.short.eventually_le_const one_pos]
    with n hn hr'' hw
  filter_upwards [hr''] with N hN x y hxy hx hy
  refine (Reverse.Average.constant (τ := row h n)
    (by positivity : 0 ≤ ε * amplitude (XY.freeState (γ n)) (2^(u n))^2) ?_).bound
  exact fun U hU W hW => point hm (by omega) (by omega) hq hn hd hC hN
    (hc (row h n) (u n) (by omega) hw) (hs' (row h n) (u n) hn hw)
    hx hy (hxy.le.trans (half_le_self (by positivity))) hU hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward
