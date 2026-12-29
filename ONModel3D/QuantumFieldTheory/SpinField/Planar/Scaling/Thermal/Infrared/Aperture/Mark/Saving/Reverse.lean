module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale

/-! All local charges, unmarked pairs and endpoint averages use the
same finite-temperature row. Their constants are chosen before the
inner exit radius or the finite free box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Qualification (amplitude)
open Current.Twist.Row.Aperture.Saving (Cell ball mean backward separated)
open Thermal.Length
open scoped ENNReal Topology

variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ}

theorem estimate (hb : Bounds) (h : Plateau γ u H) (_hH : 0 < H)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∃ C > (0:ℝ),
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(u n-q)/2 →
      x.val ∈ Contact.region V (u n) → y.val ∈ Contact.region V (u n) →
        mean (XY.freeState (row h n)) V N (u n) x.val y.val (backward (Clock.graph (row h n) N)
          (ball x.val ((2:ℝ)^(u n-q))) (ball x.val ((2:ℝ)^(u n-k)/4))
          (separated x.val ((2:ℝ)^(u n-l)) ((2:ℝ)^(u n-k)/4) (τ * Contact.clock (XY.freeState (row h n)) (u n))) x y) ≤
        ENNReal.ofReal (C * amplitude (XY.freeState (row h n)) (2^(u n))^2) := by
  obtain ⟨D,hD,hd⟩ := pair_bound hb V.L
  filter_upwards [eventually_ge_atTop V.L] with k hk
  filter_upwards [eventually_ge_atTop (k+2)] with l hl τ ht
  obtain ⟨d,C,hC,hc⟩ := Local.local_charges hb V l
  obtain ⟨F,hF,hf⟩ := Window.fixed hb d
  have he : 0 < 2*F^2 := mul_pos two_pos (sq_pos_of_pos (zero_lt_one.trans_le hF))
  refine ⟨constant D C (2*F^2) τ,constant_pos hD hC he ht,?_⟩
  filter_upwards [eventually_ge_atTop (l+2)] with q hq
  filter_upwards [h.large.eventually (eventually_ge_atTop (max q d)),h.large.eventually hc,
    h.short.eventually_le_const one_pos] with n hn hn' hw
  obtain ⟨hqj,hdj⟩ := max_le_iff.mp hn
  have hl' := Current.Twist.Row.Aperture.Saving.Forward.fourth hl (show l ≤ u n by omega)
  have hq' := Current.Twist.Row.Aperture.Saving.Forward.fourth hq hqj
  have hS : (2:ℝ)^(u n-k)/4 ≤ 2^(u n-V.L) :=
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
      (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hk (u n)))
  have hs := hS.trans (pow_le_pow_right₀ one_le_two (Nat.sub_le ..))
  filter_upwards [hn' (row h n) hw] with N hN x y hy hx _
  have hy' := hy.le.trans (half_le_self (by positivity))
  have hys := hy'.trans (hq'.trans ((div_le_self (by positivity)
    (by norm_num : (1:ℝ) ≤ 4)).trans hl'))
  have hh := hN x y hx _ _ hq' hl' hs hy'
  obtain ⟨ha,hb'⟩ := hf (row h n) (u n) hdj hw V N x.val y.val
  exact weighted hm (by omega) hD hC ht hS hys (hd (row h n) (u n) (by omega) hw) hh
    (fun i a => ⟨he.le,ha i a⟩) ⟨he.le,hb'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse
