module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Strong

/-!
# The rows of near spins are small in the mean

A spin near the center of the pair costs the volume of a small ball. The
remaining rows have integrable poles, uniformly in the two ends. Both
statements hold for a power of the rows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Insertion
open Metric Set
open scoped Topology ENNReal

variable {γ q t : ℝ} {n : ℕ} {L : Set (Point 2)}

private theorem rows_power (hγ : 0 < γ) (hq : 1 ≤ q) (u w : Point 2) (y : Config 2 n) :
    ENNReal.ofReal (∏ i, endRow γ u w y i) ^ q ≤
      (rowFactor q n * (2 ^ (q - 1) * 2 ^ (q - 1))) ^ n *
        chain (endWeight (q * (2 * γ)) u w) (pole (q * (2 * γ))) y := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 ^ (q - 1) := by
    simpa using ENNReal.rpow_le_rpow (one_le_two (α := ℝ≥0∞)) (sub_nonneg.mpr hq)
  exact (ENNReal.rpow_le_rpow (endRow_chain hγ u w y) (zero_le_one.trans hq)).trans
    (chain_power hq (fun x => endWeight_power hq (2 * γ) u w x) (fun x => by
      rw [pole_rpow]
      exact le_mul_of_one_le_left zero_le (one_le_mul h2 h2)) y)

/-- One spin in a ball of radius of order h gains the power of its volume. -/
theorem close_rows (hγ : 0 < γ) (hq : 1 ≤ q) (hq' : q * (2 * γ) < 3) (ht : 0 ≤ t)
    (hL : volume L ≠ ⊤) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ p u w : Point 2,
      ∫⁻ y in Set.univ.pi (fun _ : Fin n => L) ∩ closeSet t h p,
        ENNReal.ofReal (∏ i, endRow γ u w y i) ^ q ≤ C * ENNReal.ofReal (h ^ (3 - q * (2 * γ))) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hb : 0 < q * (2 * γ) := by positivity
  obtain ⟨A₀, hA₀, hrow⟩ := fixed_row hb hq' hL
  let A := A₀ + 3 * ENNReal.ofReal (ballCost (q * (2 * γ)) t)
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨hA₀, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩
  let E := (rowFactor q n * (2 ^ (q - 1) * 2 ^ (q - 1)) : ℝ≥0∞) ^ n
  let F := (2 * (n + 1) * A) ^ n
  have h2 : (2 : ℝ≥0∞) ^ (q - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofNat_ne_top
  have hE : E ≠ ⊤ := ENNReal.pow_ne_top
    (ENNReal.mul_ne_top (rowFactor_ne_top hq n) (ENNReal.mul_ne_top h2 h2))
  have hF : F ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)) hA)
  refine ⟨n * (E * F), ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
    (ENNReal.mul_ne_top hE hF), fun h hh h1 p u w => ?_⟩
  let D := ENNReal.ofReal (h ^ (3 - q * (2 * γ)))
  have hslot (i : Fin n) :
      ∫⁻ y in Set.univ.pi (Function.update (fun _ : Fin n => L) i (closedBall p (t * h))),
        ENNReal.ofReal (∏ i, endRow γ u w y i) ^ q ≤ E * F * D := by
    have hs := slot_integral (n := n) (t := t) (h := h) (p := p) (D := D) i hL
      ((hrow u w).mono (le_self_add : A₀ ≤ A))
      ((ball_row hb hq' hh h1 ht p u w).mono (by
        rw [← mul_assoc]
        exact mul_le_mul_left le_add_self _))
    have hm := measurable_chain (n := n) (measurable_endWeight (q * (2 * γ)) u w)
      (measurable_pole (q * (2 * γ)))
    refine (lintegral_mono fun y => rows_power hγ hq u w y).trans ?_
    rw [lintegral_const_mul _ hm, mul_assoc]
    exact mul_le_mul_right hs _
  have hsub : Set.univ.pi (fun _ : Fin n => L) ∩ closeSet t h p ⊆
      ⋃ i, Set.univ.pi (Function.update (fun _ : Fin n => L) i (closedBall p (t * h))) := by
    rintro y ⟨hy, i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, mem_closedBall, dist_eq_norm]
      exact (radius_ge _).trans hi.le
    · rw [Function.update_of_ne hj]
      exact hy j (Set.mem_univ j)
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => hslot i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Configurations with a spin near the center of the pair. -/
def nearSet (n : ℕ) (t h : ℝ) : Set (Config 2 (n + 1)) := {x | Fin.tail x ∈ closeSet t h (x 0)}

theorem nearSet_measurable (n : ℕ) (t h : ℝ) : MeasurableSet (nearSet n t h) :=
  (closePairs_measurable t h n).preimage (part n).measurable

/-- A function bounded by the rows at separated ends is small on near configurations. -/
theorem near_integral (hγ : 0 < γ) (hq : 1 ≤ q) (hq' : q * (2 * γ) < 3) (ht : 0 ≤ t)
    {A : Set (Config 2 (n + 1))} (hA : IsCompact A) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (s : ℝ) (v : Point 2), 0 < s → radius v = 1 →
      ∀ c : ℝ≥0∞, c ≠ ⊤ → ∀ Φ : Config 2 (n + 1) → ℝ≥0∞, (∀ x, Function.Injective
        (ends (x 0 - s • v) (x 0 + s • v) (Fin.tail x)) →
          Φ x ≤ c * ENNReal.ofReal (rows γ (s • v) x) ^ q) →
        ∫⁻ x in A, (nearSet n t h).indicator Φ x ≤
          C * (c * ENNReal.ofReal (h ^ (3 - q * (2 * γ)))) := by
  obtain ⟨L, hL, hbox⟩ := compact_box hA
  obtain ⟨C, hC, hc⟩ := close_rows hγ hq hq' ht hL n
  refine ⟨C * volume L, ENNReal.mul_ne_top hC hL, fun h hh h1 s v hs hv c hc₀ Φ hΦ => ?_⟩
  let f (w : Point 2 × Config 2 n) : ℝ≥0∞ := (nearSet n t h).indicator Φ (Fin.cons w.1 w.2)
  have he (x : Config 2 (n + 1)) : (nearSet n t h).indicator Φ x = f (x 0, Fin.tail x) := by
    simp only [f, Fin.cons_self_tail]
  simp only [he]
  refine (hbox f).trans ((lintegral_prod_le f).trans ?_)
  have hp (p : Point 2) : ∫⁻ y in Set.univ.pi (fun _ : Fin n => L), f (p, y) ≤
      c * (C * ENNReal.ofReal (h ^ (3 - q * (2 * γ)))) := by
    have hm : MeasurableSet (closeSet (n := n) t h p) :=
      (closePairs_measurable t h n).preimage measurable_prodMk_left
    have hf (y : Config 2 n) : f (p, y) =
        (closeSet t h p).indicator (fun y => Φ (Fin.cons p y)) y := by
      have hi : (Fin.cons p y : Config 2 (n + 1)) ∈ nearSet n t h ↔ y ∈ closeSet t h p := by
        simp only [nearSet, Set.mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero]
      by_cases hy : y ∈ closeSet t h p
      · rw [Set.indicator_of_mem hy]
        exact Set.indicator_of_mem (hi.mpr hy) Φ
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_of_notMem (fun h => hy (hi.mp h)) Φ
    simp only [hf]
    rw [lintegral_indicator hm, Measure.restrict_restrict hm, Set.inter_comm]
    refine (lintegral_mono_ae (ae_restrict_of_ae ((ae_injective_ends hs hv p n).mono
      fun y hy => ?_))).trans ((lintegral_const_mul' c _ hc₀).trans_le
        (mul_le_mul_right (hc h hh h1 p (p - s • v) (p + s • v)) c))
    have hx := hΦ (Fin.cons p y)
    simp only [Fin.cons_zero, Fin.tail_cons, rows] at hx
    exact hx hy
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end
