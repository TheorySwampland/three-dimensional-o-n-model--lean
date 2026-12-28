module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Record
import Mathlib.Tactic.Positivity

/-! Both weak-end bounds in axial units on the actual finite graph.
The complete bridge is integrated with its mass. Coincident endpoints
and endpoints with zero remaining amplitude are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian.Bridge.Chain (see)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)
open Jump (tile)
open Arrival (place)
open Filter
open PhaseDiagram.Threshold (Side Cube)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {z : Site}
    {ρ F K e c U : ℝ} {β : Band} {t : ℕ}

def Occupation (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (β : ℝ) (z : Site) (t : ℕ) (C : ℝ) : Prop :=
  let ν := XY.freeState β
  let D := tile t z
  let Z := fun r => ((t:ℝ)^3 * amplitude ν t)⁻¹ * clock q D P r
  (∀ y, ∀ i ∈ D, (∑ j ∈ D, response G q y (P j)) / D.card ≤ C * response G q y (P i)) ∧
  ∀ x y, pairs G q D P x y / ((D.card:ℝ)^2 * axial ν t) +
    see G q x y (fun r => Z r ^ 2) ≤ C * see G q x y Z

def occupationCost (K e c U : ℝ) :=
  max (4*K) (2 * (Diagonal.cost K * (e/c) + 343 * U * (1 + Diagonal.cost K)))

theorem occupation (ht : 1 ≤ t) (hc : 0 < c) (he : 0 < e)
    (hU : 0 ≤ U) (hq : 0 ≤ q) (hi : Remote.Inner β c t)
    (hl : Diagonal.Local G q (tile t z) P (tile (2*t) z)
      K (e * Weak.level β t ^ 2) (amplitude (XY.freeState β) t))
    (hm : Production.Timed G q P β z t e U) :
    Occupation G q P β z t (occupationCost K e c U) := by
  unfold Occupation
  intro ν D Z
  refine ⟨fun y i hi => (hl.mean_cost y hi).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (response_nonneg ..)),?_⟩
  intro x y
  have h₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hg : e * Weak.level β t ^ 2 ≤ e/c * axial ν t := by
    have hx := axial_floor hi (r := t) (by omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm _ c]
    exact mul_le_mul_of_nonneg_left hx he.le
  have hZ : 0 ≤ see G q x y Z := by
    have hb : 0 < amplitude ν t := hl.double
    unfold Z
    rw [Chain.see_mul,first_moment G q D P x y hq]
    exact mul_nonneg (by positivity) (div_nonneg (diagonal_nonneg ..) zero_le_two)
  exact (hl.clock_radius hq (free_axial_pos (in_band β.property).1 t) hg
    (pow_pos h₀ _) (points ht z).1 (points ht z).2 x y hU (hm x y)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hZ)

theorem record (hρ : 2 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) :
    ∃ C > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∀ (β : Band) (t : ℕ), 1 ≤ t →
        Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t →
        ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
        Occupation (freeGraph (in_band β.property).1.le (box N)) q (place N w) β z t C) ∧
      (∀ t : ℕ, 1 ≤ t → Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F t →
        ∀ᶠ M : Side in atTop, ∀ (o : Cube M) (z : Site) (q : Cube M → ℝ),
          Fresh (ball (L*t) (Region.place o z)) q →
          Occupation (Region.graph M) q (Region.place o) betaChi z t C) := by
  have hρ' := zero_le_two.trans hρ
  obtain ⟨c,hc,hi⟩ := Diagonal.inner hρ' hh hF
  obtain ⟨e,he,K,hK,L₁,h₁,hdiag⟩ := Diagonal.uniform hρ' hh hF
  obtain ⟨U,hU,m,hu⟩ := uniform hρ hh hF
  obtain ⟨L₂,_,hd⟩ := Production.inner
  have hp : 0 ≤ max U (U*e) := hU.le.trans (le_max_left ..)
  refine ⟨occupationCost K e c (max U (U*e)),
    (mul_pos (by norm_num) (zero_lt_one.trans_le hK)).trans_le (le_max_left ..),
    max L₁ L₂,h₁.trans (le_max_left ..),?_⟩
  intro L hL
  have hL' := h₁.trans ((le_max_left ..).trans hL)
  have hd' := hd L ((le_max_right ..).trans hL)
  obtain ⟨hf,hm⟩ := hdiag K le_rfl L ((le_max_left ..).trans hL)
  constructor
  · intro β t ht hr N w z q hq
    exact occupation ht hc he hp hq.nonneg (hi β t ht hr)
      (hf β t ht hr N w z q hq _ (Finset.Subset.refl _) (points ht z).1)
      (hu.free (β := β) he ht hr hL' (hd' β t ht) hq)
  intro t ht hr
  filter_upwards [hm t ht hr,hu.periodic he ht hr hL' (hd' Label.critical t ht)]
    with M hM hM' o z q hq
  exact occupation (β := Label.critical) ht hc he hp hq.1 (hi Label.critical t ht hr)
    (hM o z q hq _ (Finset.Subset.refl _) (points ht z).1) (hM' o z q hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
