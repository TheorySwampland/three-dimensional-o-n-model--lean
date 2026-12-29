module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Pool.Sampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The full volume recursion applies with new partner distributions
supported in the plane. Each nonterminal scale pays the tariff of
the two physical labels on the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open MeasureTheory NonGaussian
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram
open Current.Twist.Row Current.Twist.Row.Label.Moment
open Thermal.Length
open Thermal.Length.Return (Active)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I J} {q : I → ℝ} {P : Site → I}
    {t i v m k s l : ℕ} {p : Subdivision m k} {z : Site}
    {b g ρ F Z E c u C : ℝ} {β : Band} {ν : ProbabilityMeasure (SpinConfiguration 2)}

open NonGaussian.Encounter (cube)

variable {H K : ℝ}

theorem prices (p : Subdivision m k) (ρ F Z E H : ℝ) (hc : 0 < c) :
    ∃ a : Prices p ρ F Z E c, H/c+1 ≤ a.cost := by
  obtain ⟨a⟩ := choose_prices p ρ F Z E hc
  exact ⟨{a with
    cost := max a.cost (H/c+1)
    base := a.base.trans (le_max_left ..)
    price := a.price.trans (le_max_left ..)
    pair := a.pair.trans (le_max_left ..)},le_max_right ..⟩

private theorem tariff (hc : 0 < c) (hH : 0 ≤ H) (hK : H/c+1 ≤ K)
    (hu : c * Weak.level β t ^ 2 ≤ u)
    (hr : ∀ x ∈ plate t z, (∑ y ∈ plate t z, twoPoint (XY.freeState β) (x-y)) ≤
      H * (plate t z).card * Weak.level β t ^ 2) :
    (∑ x ∈ plate t z, ∑ y ∈ plate t z, twoPoint (XY.freeState β) (x-y)) ≤
      (K-1)*((plate t z).card:ℝ)^2*u := by
  have hk := (div_le_iff₀ hc).mp (show H/c ≤ K-1 by linarith only [hK])
  have ht : 0 ≤ K-1 := (div_nonneg hH hc.le).trans ((div_le_iff₀ hc).mpr hk)
  refine (Finset.sum_le_card_nsmul _ _ _ hr).trans ?_
  rw [nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ ((plate t z).card:ℝ)^2 * Weak.level β t^2)
  have hh' := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (K-1)*((plate t z).card:ℝ)^2)
  linarith only [hh,hh']

theorem admissible (h : Layer p t i v) (a : Prices p ρ F Z E c)
    (hH : 0 ≤ H) (hcost : H/c+1 ≤ a.cost) (hm' : 3 ≤ m)
    (hrow : ∀ x ∈ plate t z, (∑ y ∈ plate t z, twoPoint (XY.freeState β) (x-y)) ≤
      H * (plate t z).card * Weak.level β t ^ 2)
    (hρ : 0 ≤ ρ) (hF : 1 ≤ F) (hZ : 1 ≤ Z) (hc : 0 < c)
    (hm : 38 ≤ (3-(ρ+1))*m) (hK : a.paymentFactor ≤ K)
    (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t)
    (hint : Remote.Inner β c t)
    (hf : Factory (XY.freeState β) G q P z t m k ρ Z E) (o : Site) :
    let D := plate t z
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
  let A := a.supply * 2^v * d^2
  have hν := Active.band β
  have hQ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast p.radix_pos)
  have hG : 0 < Weak.level β t ^ 2 :=
    sq_pos_of_pos (Weak.level_pos (in_band β.property) h.positive)
  have hB : 0 < B := hν.amplitude_pos t
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr (plate_nonempty t z))
  have hM : 0 < M := mul_pos hN hB
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg a.supply_nonneg (by positivity)) (by positivity)
  obtain ⟨g,⟨pool⟩⟩ := Sheet.pool h a hint
  have hlow := pool_lower h a hint pool
  have hg : 0 < g := (mul_pos hc hG).trans_le hlow
  have hu := pool.upper.trans (mul_le_mul_of_nonneg_left
    ((hν.magnetic_order.antitone (p.index_bound i)).trans (h.axial_bound β)) (by norm_num))
  obtain ⟨hb,hR,hatom,h₁,h₂,h₃⟩ := a.balance hρ hQ hB hN hG hlow hg hu
  have hv := area h z
  refine ⟨b,g,a.cost*Q^6,A,343*Q^3/N,a.multiplier*Q^3,hb,hg,hR,hatom,h₁,h₂,?_,?_⟩
  · have hvol := mass_bound a hB.le hN.le v hv.1
    exact (loss_bound (R := a.multiplier) hQ hm a.cost_nonneg
      (zero_le_one.trans a.multiplier_one) a.unit_nonneg hM.le hb.le hA hvol h₃).trans
      (mul_le_mul_of_nonneg_right hK (by positivity))
  obtain ⟨s⟩ := pool.sampling hν (t := t) (by have := h.small;omega) (p.side_mesh i)
    (p.radius_pos i) (distance_large p hm') hv.2 (mul_le_mul_of_nonneg_right
      (a.supply_bound v) (by positivity : 0 ≤ d^2)) o z
  have hl : c * Weak.level β t ^ 2 ≤ u :=
    (axial_floor hint (r := 2^p.index i) (by have := h.inside;omega)).trans
      (le_mul_of_one_le_left (hν.axial_nonneg _) hZ)
  have hmean := tariff hc hH (hcost.trans (a.bounds hQ).2) hl hrow
  exact ⟨s.screen (controls h a hρ hF hZ hr hint hf pool hg) hν hA hmean o⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
