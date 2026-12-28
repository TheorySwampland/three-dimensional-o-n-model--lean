module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

/-! The two comparisons in axial units on the same physical
graph. Every exterior site is allowed, including equal terminals
or sites with zero residual radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open XY
open NonGaussian.Bridge.Chain (see)
open Jump (tile)
open Scaling.Collision.Fusion (B)
open Arrival (place four_nonneg)
open Critical.Drop (axial)
open Filter StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {D W : Finset α} {P : α → I}
    {K g b C a : ℝ}

theorem Local.mean_cost (h : Local G q D P W K g b) (y : I) {i : α} (hi : i ∈ D) :
    (∑ j ∈ D, response G q y (P j)) / D.card ≤ 4 * K * response G q y (P i) :=
  (div_le_iff₀ h.card_pos).mpr ((h.external (h.inside hi) h.inside y).trans_eq (by ring))

theorem Local.charge_radius {V : ℝ} (h : Local G q D P W K g b) (hq : 0 ≤ q) (ha : 0 < a)
    (hc : g ≤ C * a) (hV : 0 < V) (hnV : V ≤ D.card) (x y : I) :
    pairs G q D P x y / ((D.card:ℝ)^2 * a) ≤
      2 * cost K * C * see G q x y (fun r => (V * b)⁻¹ * clock q D P r) := by
  have hn := h.card_pos
  have hb := h.double
  have ht : 0 ≤ diagonal G q D P x y := Finset.sum_nonneg fun _ _ => four_nonneg ..
  have hu := (h.bound x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (cost_pos h.one).le hn.le)) ht)
  have hp : 0 ≤ pairs G q D P x y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..
  have hs := mul_le_mul_of_nonneg_right hnV (mul_nonneg hp hb.le)
  rw [Chain.see_mul, first_moment G q D P x y hq]
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_right hu hn.le]

/-- Convert also the time estimate without changing the unit used
to prove the intermediate second moment. -/
theorem Local.clock_radius {V R : ℝ} (h : Local G q D P W K g b) (hq : 0 ≤ q) (ha : 0 < a)
    (hc : g ≤ C * a) (hV : 0 < V) (hnV : V ≤ D.card) (hVR : (D.card:ℝ) ≤ R * V)
    (x y : I) {U : ℝ} (hu : 0 ≤ U)
    (hm : second G q D P x y ≤ U * (D.card:ℝ) * b *
      (diagonal G q D P x y + b / ((D.card:ℝ)*g) * pairs G q D P x y)) :
    let Z := fun r => (V*b)⁻¹ * clock q D P r
    pairs G q D P x y / ((D.card:ℝ)^2 * a) + see G q x y (fun r => Z r ^ 2) ≤
      2 * (cost K * C + R * U * (1 + cost K)) * see G q x y Z := by
  have hb := h.double
  have ht : ((V*b)⁻¹)^2 * second G q D P x y ≤
      R * U * (1 + cost K) * (diagonal G q D P x y / (V*b)) := by
    have hdiag : 0 ≤ diagonal G q D P x y := Finset.sum_nonneg fun _ _ => four_nonneg ..
    have hk := cost_pos h.one
    have hv := mul_le_mul_of_nonneg_right hVR
      (show 0 ≤ U * (1 + cost K) * b * diagonal G q D P x y by positivity)
    field_simp
    linarith only [h.absorb x y hu hm,hv]
  have h₁ := h.charge_radius hq ha hc hV hnV x y
  dsimp only
  simp only [mul_pow, Chain.see_mul, first_moment G q D P x y hq] at h₁ ⊢
  unfold second at ht
  exact (add_le_add h₁ ht).trans_eq (by ring)

theorem Local.axial_cost {β : Band} {c e : ℝ} {t : ℕ}
    (hl : Local G q D P W K (e * Weak.level β t ^ 2) (B (freeState β) t))
    (he : 0 < e) (hc : 0 < c) (hm : Remote.Inner β c t) (hq : 0 ≤ q)
    (ht : 1 ≤ t) (hn : (t:ℝ)^3 ≤ D.card) :
    let C := max (4*K) (2 * cost K * (e/c))
    let ν := freeState (β:ℝ)
    let Z := fun r => ((t:ℝ)^3 * B ν t)⁻¹ * clock q D P r
    (∀ y, ∀ i ∈ D, (∑ j ∈ D, response G q y (P j)) / D.card ≤ C * response G q y (P i)) ∧
      ∀ x y, pairs G q D P x y / ((D.card:ℝ)^2 * axial ν t) ≤ C * see G q x y Z := by
  intro C ν Z
  refine ⟨fun y i hi => (hl.mean_cost y hi).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (response_nonneg ..)), ?_⟩
  intro x y
  have hg : e * Weak.level β t^2 ≤ e/c * axial ν t := by
    have hx : c * Weak.level β t ^ 2 ≤ axial ν t := by
      apply hm
      rw [Critical.mem_box_norm, Pi.norm_single, Int.norm_natCast]
      exact Nat.cast_le.mpr (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left hx he.le
  have hv : 0 ≤ see G q x y Z := by
    have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
    have hb : 0 < B ν t := hl.double
    unfold Z
    rw [Chain.see_mul, first_moment G q D P x y hq]
    exact mul_nonneg (by positivity) (div_nonneg
      (Finset.sum_nonneg fun _ _ => four_nonneg ..) zero_le_two)
  exact (hl.charge_radius hq (free_axial_pos (in_band β.property).1 t) hg
    (pow_pos (Nat.cast_pos.mpr ht) _) hn x y).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hv)

theorem record {ρ F : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F) :
    ∃ C > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∀ (β : Band) (t : ℕ), 1 ≤ t →
      NonGaussian.Charge.Regular (B (freeState β)) (-ρ) F t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
      let G := freeGraph (in_band β.property).1.le (box N)
      let P := place N w
      let ν := freeState (β:ℝ)
      let Z := fun r => ((t:ℝ)^3 * B ν t)⁻¹ * clock q D P r
      (∀ y, ∀ i ∈ D, (∑ j ∈ D, response G q y (P j)) / D.card ≤ C * response G q y (P i)) ∧
        ∀ x y, pairs G q D P x y / ((D.card:ℝ)^2 * axial ν t) ≤ C * see G q x y Z := by
  obtain ⟨c,hc,hi⟩ := Diagonal.inner hρ hρ' hF
  obtain ⟨e,he,K,hK,R,hR,h⟩ := physical_inner hρ hρ' hc hF
  refine ⟨max (4*K) (2 * cost K * (e/c)),
    (mul_pos (by norm_num) (zero_lt_one.trans_le hK)).trans_le (le_max_left ..),
    R,hR,?_⟩
  intro L hL β t ht hr N w z q hq D hD hn
  have hm := hi β t ht hr
  have hl := h K le_rfl L hL β t ht hm hr N w z q hq D hD hn
  exact hl.axial_cost he hc hm hq.nonneg ht hn

theorem periodic_record {ρ F : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) :
    ∃ C > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∀ t : ℕ, 1 ≤ t →
      NonGaussian.Charge.Regular (B (freeState NonGaussian.betaChi)) (-ρ) F t →
      ∀ᶠ M : Side in atTop, ∀ (o : Cube M) (z : Site) (q : Cube M → ℝ),
      Fresh (ball (L*t) (Region.place o z)) q → ∀ D ⊆ tile t z, (t:ℝ)^3 ≤ D.card →
      let G := Region.graph M
      let P := Region.place o
      let ν := freeState NonGaussian.betaChi
      let Z := fun r => ((t:ℝ)^3 * B ν t)⁻¹ * clock q D P r
      (∀ y, ∀ i ∈ D, (∑ j ∈ D, response G q y (P j)) / D.card ≤ C * response G q y (P i)) ∧
        ∀ x y, pairs G q D P x y / ((D.card:ℝ)^2 * axial ν t) ≤ C * see G q x y Z := by
  obtain ⟨c,hc,hi⟩ := Diagonal.inner hρ hh hF
  obtain ⟨e,he,K,hK,R,hR,h⟩ := periodic_inner hρ hh hc hF
  refine ⟨max (4*K) (2 * cost K * (e/c)),
    (mul_pos (by norm_num) (zero_lt_one.trans_le hK)).trans_le (le_max_left ..),
    R,hR,?_⟩
  intro L hL t ht hr
  have hm := hi Label.critical t ht hr
  filter_upwards [h K le_rfl L hL t ht hm hr] with M hM o z q hq D hD hn
  exact (hM o z q hq D hD hn).axial_cost (β := Label.critical) he hc hm hq.1 ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
