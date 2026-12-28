module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Subdivision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

/-! Convert a subdivision layer to a dyadic displacement, with the
comparison to the outer scale uniform in the centre of the cube. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian
open Qualification (amplitude)
open NonGaussian.Threshold (axial)
open NearLeg (width)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile)

variable {m k t n i v : ℕ} {p : Subdivision m k} {β : Band}
    {ρ F Z E c g : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

structure Layer (p : Subdivision m k) (t i v : ℕ) : Prop where
  small : 4*p.radius i ≤ t
  lower : t ≤ side p.radix p.half (i+1) * p.radix^v
  upper : side p.radix p.half (i+1) * p.radix^v ≤ p.enlargement*t

theorem Subdivision.layer (p : Subdivision m k) (ht : 1 ≤ t)
    (hl : 6*t+1 ≤ side p.radix p.half n)
    (hu : ∀ i < n, side p.radix p.half i ≤ 6*t) (hi : i < n) :
    Layer p t i (n-(i+1)) := by
  refine ⟨p.radius_small hu hi,?_,?_⟩
  · rw [p.level_eq hi];omega
  rw [p.level_eq hi]
  exact p.root_upper ht hu

theorem Subdivision.index_bound (p : Subdivision m k) (i : ℕ) :
    2^p.index i ≤ p.radius i := Nat.le_mul_of_pos_left _ (by have := p.width;omega)

namespace Layer

variable (h : Layer p t i v)
include h

theorem positive : 1 ≤ t := by have := h.small;have := p.radius_pos i;omega

theorem inside : 2^p.index i ≤ t := by
  have := h.small
  have := p.index_bound i
  omega

theorem outer : t ≤ p.lengthFactor * p.radix^v * 2^p.index i := by
  rw [mul_right_comm,← p.side_index]
  exact h.lower

theorem outer_real : (t:ℝ)/2^p.index i ≤ p.lengthFactor*(p.radix:ℝ)^v := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h.outer

theorem axial_bound (β : Band) :
    axial (XY.freeState β) (2^p.index i) ≤
      magneticPrice p * ((p.radix:ℝ)^v)^3 * Weak.level β t ^ 2 := by
  have hp : 0 < p.lengthFactor * p.radix^v :=
    Nat.pos_of_mul_pos_right (lt_of_lt_of_le h.positive h.outer)
  refine (axial_ceiling h.positive hp h.outer).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_pow,mul_pow,magneticPrice]
  ring

theorem volume (z : Site) :
    let d := (side p.radix p.half (i+1):ℝ)
    let Q := (p.radix:ℝ)^v
    let N := ((tile t z).card:ℝ)
    d^3*Q^3 ≤ (p.enlargement:ℝ)^3*N ∧ (d^3)⁻¹ ≤ 343*Q^3/N := by
  intro d Q N
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr h.positive
  have hn : 0 < N := lt_of_lt_of_le (by positivity) (points h.positive z).1
  have hd : (t:ℝ) ≤ d*Q := by unfold d Q;exact_mod_cast h.lower
  have hu : d*Q ≤ p.enlargement*(t:ℝ) := by unfold d Q;exact_mod_cast h.upper
  constructor
  · rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) hu 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (points h.positive z).1 (by positivity)
  have hp : 0 < d := pos_of_mul_pos_left (ht.trans_le hd) (by positivity)
  rw [inv_le_iff_one_le_mul₀' (by positivity),← mul_div_assoc,le_div_iff₀ hn,one_mul]
  refine (points h.positive z).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hd 3)
    (by norm_num : (0:ℝ) ≤ 343)).trans_eq (by ring)

theorem pool (a : Prices p ρ F Z E c) (hint : Remote.Inner β c t) :
    ∃ g, Nonempty (Pool (XY.freeState β) (p.radius i) (a.bins v) g) := by
  have hν := Active.band β
  apply find_pool hν (p.radius_pos i)
  refine (hν.magnetic_order.antitone (p.index_bound i)).trans ((h.axial_bound β).trans ?_)
  refine (mul_le_mul_of_nonneg_right (a.interval_bound v) (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (axial_floor hint (by have := h.small;omega)) (by positivity)

theorem charge (a : Prices p ρ F Z E c) (hν : Active ν)
    (hρ : 0 ≤ ρ) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (hr : Charge.Regular (amplitude ν) (-ρ) F t) :
    let b := a.charge*((p.radix:ℝ)^v)^ρ*amplitude ν t
    9 * amplitude ν (2^p.index i/4) ≤ b ∧
    9 * Z * width ν ρ (p.index i) ≤ b := by
  intro b
  have hb := (hν.amplitude_pos t).le
  have hf := zero_le_one.trans hF
  have hz := zero_le_one.trans hZ
  let Q := (p.radix:ℝ)^v
  have hx : 9*Z*((4*p.lengthFactor*Q)^ρ*(F*amplitude ν t)) ≤ b := by
    rw [Real.mul_rpow (by positivity) (by unfold Q;positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a.growth (by unfold Q;positivity : 0 ≤ Q^ρ)) hb)
    ring
  have ht : 4*((t:ℝ)/2^p.index i) ≤ 4*p.lengthFactor*Q := by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left h.outer_real (by norm_num)
  have hv : (t:ℝ)/2^p.index i ≤ 4*p.lengthFactor*Q :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans ht
  constructor
  · refine le_trans (mul_le_mul (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 9) hZ)
      (quarter_at hr h.inside (p.index_two i)) (hν.amplitude_pos _).le (by positivity)) ?_
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) ht hρ) (by positivity)) (by positivity)) hx
  refine le_trans (mul_le_mul_of_nonneg_left (width_at hr h.inside)
    (by positivity : 0 ≤ 9*Z)) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hv hρ) (by positivity)) (by positivity)) hx

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! The independent factors use marginals of order one over the
volume of the current cube. Compare each such marginal both with
the charge mass and with the normalized pair weight. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
variable {m k : ℕ} {p : Subdivision m k} {ρ F Z E c : ℝ}
    {g G N Q B : ℝ}

namespace Prices

variable (a : Prices p ρ F Z E c)

theorem balance (hρ : 0 ≤ ρ) (hQ : 1 ≤ Q) (hB : 0 < B) (hN : 0 < N)
    (hG : 0 < G) (hg : c*G ≤ g) (hgp : 0 < g)
    (hu : g ≤ 4 * (magneticPrice p * Q^3 * G)) :
    let atom := 343*Q^3/N
    let R := a.multiplier*Q^3
    let b := a.charge*Q^ρ*B
    let w := (N^2*G)⁻¹
    0 < b ∧ 1 ≤ R ∧ N⁻¹ ≤ atom ∧ atom*(N*B) ≤ R*b ∧ atom^2 ≤ R^2*g*w ∧
    w*g*N^2 ≤ R := by
  intro atom R b w
  have hq := zero_lt_one.trans_le hQ
  have hr := a.multiplier_one
  have ht := zero_lt_one.trans_le hr
  have hb : B ≤ b :=
    le_mul_of_one_le_left hB.le
      (one_le_mul_of_one_le_of_one_le a.positive (Real.one_le_rpow hQ hρ))
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hQ)
  refine ⟨hB.trans_le hb,hR,?_,?_,?_,?_⟩
  · unfold atom
    rw [← one_div]
    exact div_le_div_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hQ)) hN.le
  · calc
      _ = 343*Q^3*B := by unfold atom;field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right a.large (by positivity)) hb hB.le
        (zero_le_one.trans hR)
  · have hh : 343^2 * G ≤ a.multiplier^2*g := by
      refine (mul_le_mul_of_nonneg_right a.square hG.le).trans ?_
      rw [mul_assoc,sq]
      exact (mul_le_mul_of_nonneg_left hg ht.le).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le hr) hgp.le)
    unfold w
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ = Q^6 * (343^2 * G) := by unfold atom;field_simp
      _ ≤ Q^6 * (a.multiplier^2*g) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by unfold R;ring
  have hg' : g ≤ R * G :=
    hu.trans ((le_of_eq (by ring : 4 * (magneticPrice p * Q^3 * G) =
      4*magneticPrice p * Q^3 * G)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a.magnetic (by positivity)) hG.le))
  calc
    _ = g/G := by unfold w;field_simp
    _ ≤ _ := (div_le_iff₀ hG).mpr hg'

theorem bounds (hQ : 1 ≤ Q) :
    E * (a.multiplier*Q^3)^2 ≤ a.cost*Q^6 ∧ a.cost ≤ a.cost*Q^6 := by
  refine ⟨?_,le_mul_of_one_le_right a.cost_nonneg (one_le_pow₀ hQ)⟩
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right a.price (by have := zero_lt_one.trans_le hQ;positivity :
      0 ≤ Q^6))

end Prices

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! At every nonterminal layer the protected pool supplies the
two independent positions used to pay for each marked vertex. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian
open Qualification (amplitude)
open NonGaussian.Threshold (axial)
open NonGaussian.Encounter (cube)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile)

namespace Layer

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I J} {q : I → ℝ} {P : Site → I} {z : Site}
    {m k t i v : ℕ} {p : Subdivision m k} {β : Band}
    {ρ F Z E c g K : ℝ} (h : Layer p t i v) (a : Prices p ρ F Z E c)

include h

theorem pool_lower (hint : Remote.Inner β c t)
    (pool : Pool (XY.freeState β) (p.radius i) (a.bins v) g) :
    c * Weak.level β t ^ 2 ≤ g := by
  refine (axial_floor hint (r := 6*p.radius i) (by have := h.small;omega)).trans ?_
  exact (le_mul_of_one_le_left ((Active.band β).axial_nonneg _)
    (by norm_num : (1:ℝ) ≤ 2)).trans pool.lower

theorem controls (hρ : 0 ≤ ρ) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t)
    (hint : Remote.Inner β c t)
    (hf : Factory (XY.freeState β) G q P z t m k ρ Z E)
    (pool : Pool (XY.freeState β) (p.radius i) (a.bins v) g)
    (hg : 0 < g) :
    let Q := (p.radix:ℝ)^v
    Controls (XY.freeState β) G q P (tile t z) m (p.radius i) (p.mesh i)
      (a.charge*Q^ρ*amplitude (XY.freeState β) t) g
      (Z*axial (XY.freeState β) (2^p.index i)) (a.cost*Q^6) := by
  intro Q
  have hν := Active.band β
  have hQ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast p.radix_pos)
  have ha := h.charge a hν hρ hF hZ hr
  have hs := a.bounds hQ
  apply hf (p.index i) (p.radius i) (p.bound i) (p.mesh i) _ _ _
    (a.multiplier*Q^3) le_rfl h.small (Nat.mul_le_mul_right _ p.spread)
    (p.mesh_eq i).ge hg pool.lower _ ha.1 ha.2 _ _ hs.1 (a.base.trans hs.2)
  · have hd := p.decrease hν _ (p.radius_pos i)
    rw [Subdivision.bound]
    exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_of_eq (by ring : 2*(threshold m * axial (XY.freeState β) (6*p.radius i)) =
        threshold m * (2*axial (XY.freeState β) (6*p.radius i)))).trans
        (mul_le_mul_of_nonneg_left pool.lower (threshold_pos m).le))
  · exact one_le_mul_of_one_le_of_one_le a.multiplier_one (one_le_pow₀ hQ)
  have hp := zero_lt_one.trans_le hQ
  have ht := zero_lt_one.trans_le a.multiplier_one
  calc
    _ ≤ Z * (magneticPrice p * Q^3 * Weak.level β t ^ 2) :=
      mul_le_mul_of_nonneg_left (h.axial_bound β) (zero_le_one.trans hZ)
    _ = Z * magneticPrice p * (Q^3 * Weak.level β t ^ 2) := by ring
    _ ≤ a.multiplier * c * (Q^3 * Weak.level β t ^ 2) :=
      mul_le_mul_of_nonneg_right a.decrease (by positivity)
    _ = a.multiplier * Q^3 * (c * Weak.level β t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.pool_lower a hint pool) (by positivity)

theorem admissible (hρ : 0 ≤ ρ) (hF : 1 ≤ F) (hZ : 1 ≤ Z) (hc : 0 < c)
    (hm : 38 ≤ (3-ρ)*m) (hK : a.paymentFactor ≤ K)
    (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t)
    (hint : Remote.Inner β c t)
    (hf : Factory (XY.freeState β) G q P z t m k ρ Z E) (o : Site) :
    let D := tile t z
    let M := D.card * amplitude (XY.freeState β) t
    let w := ((D.card:ℝ)^2 * Weak.level β t ^ 2)⁻¹
    Admissible G q D (cube o (side p.radix p.half (i+1))) P m (p.mesh i) o
      M w ((p.radix:ℝ)^v) K := by
  intro D M w
  let N := (D.card:ℝ)
  let B := amplitude (XY.freeState β) t
  let Q := (p.radix:ℝ)^v
  let d := (side p.radix p.half (i+1):ℝ)
  let b := a.charge*Q^ρ*B
  let u := Z * axial (XY.freeState β) (2^p.index i)
  let A := a.supply * 2^v * d^3
  have hν := Active.band β
  have hQ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast p.radix_pos)
  have hG : 0 < Weak.level β t ^ 2 :=
    sq_pos_of_pos (Weak.level_pos (in_band β.property) h.positive)
  have hB : 0 < B := hν.amplitude_pos t
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr (points_nonempty h.positive z))
  have hM : 0 < M := mul_pos hN hB
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg a.supply_nonneg (by positivity)) (by positivity)
  obtain ⟨g,⟨pool⟩⟩ := h.pool a hint
  have hlow := h.pool_lower a hint pool
  have hg : 0 < g := (mul_pos hc hG).trans_le hlow
  have hu := pool.upper.trans (mul_le_mul_of_nonneg_left
    ((hν.magnetic_order.antitone (p.index_bound i)).trans (h.axial_bound β)) (by norm_num))
  obtain ⟨hb,hR,hatom,h₁,h₂,h₃⟩ := a.balance hρ hQ hB hN hG hlow hg hu
  have hv := h.volume z
  refine ⟨b,g,a.cost*Q^6,A,343*Q^3/N,a.multiplier*Q^3,hb,hg,hR,hatom,h₁,h₂,?_,?_⟩
  · have hvol := a.mass_bound hB.le (by positivity : 0 ≤ d) hN.le v hv.1
    exact (loss_bound (R := a.multiplier) hQ hm a.cost_nonneg
      (zero_le_one.trans a.multiplier_one) a.unit_nonneg hM.le hb.le hA hvol h₃).trans
      (mul_le_mul_of_nonneg_right hK (by positivity))
  obtain ⟨s⟩ := pool.sampling hν (t := t) (by have := h.small;omega) (p.side_mesh i)
    (p.radius_pos i) p.distance_pos hv.2 (mul_le_mul_of_nonneg_right
      (a.supply_bound v) (by positivity : 0 ≤ d^3)) o z
  have hl : c * Weak.level β t ^ 2 ≤ u :=
    (axial_floor hint (r := 2^p.index i) (by have := h.inside;omega)).trans
      (le_mul_of_one_le_left (hν.axial_nonneg _) hZ)
  have hmean := tariff_mean h.positive z hc hl (a.pair.trans (a.bounds hQ).2)
  exact ⟨s.screen (h.controls a hρ hF hZ hr hint hf pool hg) hν hA hmean o⟩

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! A lower bound at radius one supplies a positive power of the
outer radius. This pays for the unrestricted bottom level and for
the case of an outer charge mass less than one. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open NonGaussian
open Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open StatisticalMechanics.PhaseDiagram
open Jump (tile)

variable {ρ F H B N K : ℝ} {t m k n : ℕ}

theorem uniform_floor (ρ : ℝ) (hF : 1 ≤ F) :
    ∃ H > (0:ℝ), ∀ (β : Band) (t : ℕ), 1 ≤ t →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t →
      1 ≤ H * (t:ℝ)^ρ * amplitude (XY.freeState β) t := by
  let δ := Critical.Drop.axial (XY.freeState (betaChi/2)) 1 ^ 2
  have hd : 0 < δ := sq_pos_of_pos (free_axial_pos
    (half_pos NonGaussian.Threshold.betaChi_pos) 1)
  have hf := zero_lt_one.trans_le hF
  refine ⟨δ⁻¹*F,by positivity,?_⟩
  intro β t ht hr
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have he := hr 1 le_rfl ht
  rw [Nat.cast_one,one_div,Real.rpow_neg (by positivity),Real.inv_rpow ht'.le,inv_inv] at he
  rw [mul_assoc (δ⁻¹),mul_assoc (δ⁻¹),le_inv_mul_iff₀ hd,mul_one]
  exact (Ratio.floor β.property (n := 1) le_rfl).trans he

theorem radius_power (ht : 1 ≤ t)
    (hN : (t:ℝ)^3 ≤ N) (hl : 1 ≤ H*(t:ℝ)^ρ*B)
    (hm : 4 ≤ (3-ρ)*((m-1:ℕ):ℝ)) :
    (t:ℝ)^4 ≤ (H*(N*B))^(m-1) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hh : (t:ℝ)^(3-ρ) ≤ H*(N*B) := by
    rw [Real.rpow_sub ht₀, Real.rpow_ofNat,div_le_iff₀ (by positivity)]
    calc
      _ ≤ N*1 := by simpa only [mul_one] using hN
      _ ≤ N*(H*(t:ℝ)^ρ*B) := mul_le_mul_of_nonneg_left hl (le_trans (by positivity) hN)
      _ = _ := by ring
  have he := Real.rpow_le_rpow_of_exponent_le ht' hm
  rw [Real.rpow_ofNat,Real.rpow_mul_natCast ht₀.le] at he
  exact he.trans (pow_le_pow_left₀ (by positivity) hh _)

theorem little (hH : 0 < H) (ht : 1 ≤ t) (hB : 0 < B) (hN : 0 ≤ N) (hh : ρ < 3)
    (hl : 1 ≤ H*(t:ℝ)^ρ*B)
    (hp : (t:ℝ)^4 ≤ (H*(N*B))^(m-1)) (hm : N*B ≤ 1) :
    1 ≤ (H*H^(m-1))*B := by
  have he := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (t:ℝ) by exact_mod_cast ht)
    (show ρ ≤ 4 by linarith only [hh])
  rw [Real.rpow_ofNat] at he
  have hx := (he.trans hp).trans (pow_le_pow_left₀ (by positivity)
    (show H*(N*B) ≤ H from mul_le_of_le_one_right hH.le hm) _)
  exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hH.le) hB.le)

def bottomCost (p : Subdivision m k) (H : ℝ) :=
  (p.enlargement:ℝ)^4 * H^(m-1) * (((2:ℝ)*p.half)^3)^m

theorem bottom_cost (p : Subdivision m k) (ht : 1 ≤ t)
    (hN : 0 ≤ N) (hB : 0 < B)
    (hu : ∀ i < n, side p.radix p.half i ≤ 6*t)
    (hp : (t:ℝ)^4 ≤ (H*(N*B))^(m-1))
    (hK : bottomCost p H ≤ K) :
    (ratio p.radix n 0)^4 * (((2:ℝ)*p.half)^3)^m ≤ K*(N*B)^(m-1) := by
  have h₁ : ratio p.radix n 0 ≤ (p.enlargement:ℝ)*t := by
    rw [ratio,Nat.sub_zero]
    have he : p.radix^n ≤ side p.radix p.half n :=
      Nat.le_mul_of_pos_right _ (by have := p.half_pos;omega)
    exact_mod_cast he.trans (p.root_upper ht hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (by positivity))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold ratio;positivity)
    h₁ 4) (by positivity : 0 ≤ (((2:ℝ)*p.half)^3)^m)).trans ?_
  rw [mul_pow (p.enlargement:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ (p.enlargement:ℝ)^4)) (by positivity :
      0 ≤ (((2:ℝ)*p.half)^3)^m)).trans_eq ?_
  rw [mul_pow H]
  unfold bottomCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! Uniform occupation inequality on an arbitrary charge record.
Only the finite graph supplying the protected words varies between
the ordinary and the identified versions. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open NonGaussian
open Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I J} {q : I → ℝ} {P : Site → I} {z : Site}
    {ρ F Z E U : ℝ} {β : Band} {m k t : ℕ}

theorem small_timed (hq : 0 ≤ q) (hu : q ≤ 1)
    (h : 1 ≤ U * amplitude (XY.freeState β) t) :
    Production.Timed G q P β z t 1 U := by
  intro y v D b
  have hb : 0 < b := (Active.band β).amplitude_pos t
  have hd := diagonal_nonneg G q D P y v
  have hp := pairs_nonneg G q D P y v
  have hu' : 0 < U := pos_of_mul_pos_left (zero_lt_one.trans_le h) hb.le
  have he := mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ (D.card:ℝ) * diagonal G q D P y v)
  refine (small_second y v hq hu D P).trans ?_
  calc
    _ ≤ 1*(D.card * diagonal G q D P y v) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (half_le_self hd) (Nat.cast_nonneg _)
    _ ≤ U*b*(D.card * diagonal G q D P y v) := he
    _ = U*D.card*b*diagonal G q D P y v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem uniform_factory (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F)
    (hk : 72 ≤ k) (hZ : 1 ≤ Z) (E : ℝ)
    (ho : Odd m) (hm : 3 ≤ m)
    (h₁ : 38 ≤ (3-ρ)*m) (h₂ : 4 ≤ (3-ρ)*((m-1:ℕ):ℝ)) :
    ∃ U > (0:ℝ), ∀ (β : Band) (t : ℕ), 1 ≤ t →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t →
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
        {G : NonGaussian.Bridge.Graph I J} {q : I → ℝ} {P : Site → I} {z : Site},
        0 ≤ q → q ≤ 1 → Factory (XY.freeState β) G q P z t m k ρ Z E →
        Production.Timed G q P β z t 1 U := by
  obtain ⟨p⟩ := subdivision m hk
  obtain ⟨c,hc,hint⟩ := Diagonal.inner hρ hh hF
  obtain ⟨H,hH,hfloor⟩ := uniform_floor ρ hF
  obtain ⟨a⟩ := choose_prices p ρ F Z E hc
  let K := max 1 (max a.paymentFactor (bottomCost p H))
  have hK : 1 ≤ K := le_max_left ..
  have hk' : a.paymentFactor ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hk'' : bottomCost p H ≤ K := (le_max_right ..).trans (le_max_right ..)
  let U := max (price (2*K)) (H*H^(m-1))
  have hp : 0 < U := lt_of_lt_of_le (by positivity : 0 < H * H^(m-1)) (le_max_right ..)
  refine ⟨U,hp,?_⟩
  intro β t ht hr I J _ _ _ G q P z hq hu hf
  let D := tile t z
  let b := amplitude (XY.freeState β) t
  have hb : 0 < b := (Active.band β).amplitude_pos t
  have hg : 0 < Weak.level β t ^ 2 :=
    sq_pos_of_pos (Weak.level_pos (in_band β.property) ht)
  have hl := hfloor β t ht hr
  have hrad := radius_power ht (points ht z).1 hl h₂
  by_cases hM : 1 ≤ D.card*b
  · obtain ⟨n,ha,hs⟩ := p.root t
    have hcost := bottom_cost p ht (Nat.cast_nonneg D.card) hb hs hrad hk''
    have hu' : Production.Timed G q P β z t 1 (price (2*K)) := by
      intro y v D' b'
      rw [one_mul]
      apply second_of_screens y v hq hu (points_nonempty ht z) hb hg hM p.radix_pos
        p.half_pos hm ho hK p.radix_large (p.window z ha) hcost
      intro i hi o
      exact (p.layer ht ha hs hi).admissible a hρ hF hZ hc h₁ hk' hr (hint β t ht hr) hf o
    exact hu'.adjust (β := β) zero_lt_one (le_max_left ..) (by rw [mul_one];exact le_max_left ..)
  apply small_timed (β := β) hq hu
  exact (little hH ht hb (Nat.cast_nonneg D.card) hh hl hrad (not_le.mp hM).le).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hb.le)

theorem uniform (hρ : 2 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) :
    ∃ U > (0:ℝ), ∃ m : ℕ, Production.Clock ρ F U m := by
  have hρ' := zero_le_two.trans hρ
  obtain ⟨m,ho,hm,h₁,h₂⟩ := choose_order hh
  obtain ⟨k,hk,Z,hZ,E,_,hf⟩ := free_factory hρ' hh m
  obtain ⟨U,hU,hu⟩ := uniform_factory hρ' hh hF hk hZ E ho hm h₁ h₂
  refine ⟨U,hU,m,?_⟩
  intro β t ht hr I J _ _ _ G q P z hq hl hh'
  exact hu β t ht hr hq hl (hf β t hh')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
