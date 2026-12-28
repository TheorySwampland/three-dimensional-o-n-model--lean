module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching

/-!
# Odd magnetic polynomials in a field-free window

An odd number of transverse legs forces one marked response to
the transverse field. All remaining factors are paid for by one
local addition to the aligned field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Odd

open LayerBridge.Twist (graphWeight)
open Critical.Cut (box_subset)
open NonGaussian.Threshold (betaChi_pos)

variable {Ω : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {R r d : ℕ} {C D : ℝ} {y : Site}

private theorem reduce_cost {n d : ℕ} {X Y Z T A B k : ℝ}
    (hn : n ≤ d) (hY : 0 ≤ Y) (hZ : 0 < Z) (hT : 0 ≤ T)
    (hk : 0 ≤ k) (hB : 0 < B) (hle : T ≤ A * Z)
    (h : Z * |X| ≤ n * (2 * ((n-1).factorial : ℝ) * (T * (k / B * Y)))) :
    |X| ≤ (d * (2 * (d.factorial : ℝ)) * A * k) / B * Y := by
  apply le_of_mul_le_mul_left _ hZ
  refine h.trans ?_
  calc
    _ ≤ d * (2 * (d.factorial : ℝ) * (A * Z * (k / B * Y))) := by
      have hm := Nat.factorial_le (show n-1 ≤ d by omega)
      gcongr
    _ = _ := by ring

/-- The estimate for one word on a finite graph. -/
theorem single {E : Type} [Fintype E]
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 < C)
    (x z : E → ↥Ω) {L : E → ℝ} {a b : Site → ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : move y (box (18*r)) ⊆ Ω)
    (hc : Z (graphWeight x z L) (a+b+trial ν r y C) ≤
      D * ∫ u, Positive.tilt (graphWeight x z L) a b u ∂XY.product ↥Ω)
    (P : Monomial r) (hp : P.Bound ν d C) (ho : P.OddBoth) :
    |Twist.average (Positive.tilt (graphWeight x z L) a b)
      (sample Ω (fun σ => P.eval (QFTInfra.Lattice.MaximalCorrelation.translate y σ)))| ≤
      (d * (2 * (d.factorial : ℝ)) * D * C) / Report.unit ν r *
      ∑ i ∈ region Ω (move y (box (18*r))), Positive.U (graphWeight x z L) (a+b) b i := by
  have hq := trial_nonneg (y := y) hν hr hC.le
  have hm := mean_bound x z (k := P.color) hL (Positive.values_nonneg ha)
    (Positive.values_nonneg hb) (Positive.values_nonneg hq) (window_bound hp Ω y)
    Finset.univ (ho 1)
  have hz : 0 < ∫ u, Positive.tilt (graphWeight x z L) a b u ∂XY.product ↥Ω := by
    rw [Positive.Z_tilt]
    exact Positive.Plane.Z_pos ..
  have hn : 0 ≤ ∑ i ∈ region Ω (move y (box (18*r))),
      Positive.U (graphWeight x z L) (a+b) b i :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hb j.val) (K_nonneg _ _ hL _ _ _)
  refine reduce_cost hp.degree hn hz (Z_pos x z L _).le hC.le (Report.unit_pos hν hr) hc ?_
  rw [Positive.Z_tilt, Positive.Z_graph, Positive.values_add, Positive.values_add,
    sample_mean _ _ _ _ _ hy, ← response x z L a b ν r y C]
  simpa only [Finset.card_univ, Fintype.card_fin] using hm

theorem radius_le (hy : move y (box (128*r)) ⊆ Pressure.middle R) : r ≤ R := by
  have hc := Finset.card_le_card (hy.trans (Finset.sdiff_subset))
  rw [move, Finset.card_map, PhaseDiagram.Pressure.box_card, PhaseDiagram.Pressure.box_card] at hc
  by_contra h
  exact (not_lt_of_ge hc) (Nat.pow_lt_pow_left (by omega) (by decide))

theorem empty_field (hR : 1 ≤ R) (t : ℝ) {w : Site → ℝ}
    (hy : move y (box (128*r)) ⊆ Pressure.middle R)
    (hw : ∀ x ∈ move y (box (128*r)), w x = 0) :
    ∀ x ∈ move y (box (128*r)), (Positive.v R t + w + Positive.u R t) x = 0 := by
  intro x hx
  obtain ⟨hi, ho⟩ := Finset.mem_sdiff.mp (hy hx)
  have he : x ∉ Pressure.seam R := fun h =>
    (Finset.mem_sdiff.mp h).2 (box_subset (by omega : 6*R ≤ 8*R-1) hi)
  have hu : x ∉ Pressure.inner R := fun h =>
    ho (box_subset (by omega : R ≤ 2*R) (Finset.mem_inter.mp h).1)
  simp [Positive.u, Positive.v, hu, he, hw x hx]

/-- The cost combines the local dose with the original phase comparison. -/
theorem cost (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ (R : ℕ) (o : ↥(Pressure.volume R))
      (t : ℝ), 0 < t → ∀ w : Site → ℝ, 0 ≤ w → (∀ x ∉ Pressure.middle R, w x = 0) →
      ∀ y : Site, move y (box (128*r)) ⊆ Pressure.middle R →
      (∀ x ∈ move y (box (128*r)), w x = 0) →
      let a := Positive.v R t + w
      let b := Positive.u R t
      Z (Positive.W o) (a+b+trial ν r y C) ≤
        D * ∫ z, Positive.tilt (Positive.W o) a b z ∂XY.product ↥(Pressure.volume R) := by
  obtain ⟨A, ha, hd⟩ := trial_cost hν ht hC
  obtain ⟨B, hb, hu⟩ := Positive.comparison ht
  obtain ⟨n, hn⟩ := eventually_atTop.mp hu
  refine ⟨A*B, mul_pos ha hb, ?_⟩
  filter_upwards [hd, eventually_ge_atTop n, eventually_ge_atTop 1] with r hr hrn hr'
  intro R o t ht' w hw hsup y hy hz a b
  have hR := radius_le hy
  have he := hn R (hrn.trans hR) o t ht' w hw hsup
  rw [show Positive.u R t + Positive.v R t + w = a + b by unfold a b; abel] at he
  have h₁ := add_nonneg (Positive.v_nonneg R ht'.le) hw
  have h₂ := Positive.u_nonneg R ht'.le
  rw [mul_assoc]
  exact (hr y _ o _ (Positive.W_nonneg R)
    (XY.freeCoupling_le betaChi_pos.le le_rfl (Pressure.left_subset R))
    (a+b) (add_nonneg h₁ h₂) (empty_field (hr'.trans hR) t hy hz)).trans
    (mul_le_mul_of_nonneg_left he ha.le)

end Odd

open LayerBridge.Twist (graphWeight)
open Critical.Cut (box_subset)

/-- Odd magnetic words in an empty part of the annulus, with the
transverse response to the inner field on the original graph. -/
theorem odd_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, ∀ (R : ℕ) (o : ↥(Pressure.volume R))
      (t : ℝ), 0 < t → ∀ w : Site → ℝ, 0 ≤ w → (∀ x ∉ Pressure.middle R, w x = 0) →
      ∀ y : Site, move y (box (128*r)) ⊆ Pressure.middle R →
      (∀ x ∈ move y (box (128*r)), w x = 0) →
      ∀ P : Poly r, P.Bound ν d C → P.OddBoth →
      |Twist.average (Positive.tilt (Positive.W o) (Positive.v R t + w) (Positive.u R t))
        (sample _ (fun σ => P.eval (QFTInfra.Lattice.MaximalCorrelation.translate y σ)))| ≤
        B / Report.unit ν r *
          ∑ i ∈ region (Pressure.volume R) (move y (box (18*r))),
            Positive.U (Positive.W o) (Positive.u R t + Positive.v R t + w) (Positive.u R t) i := by
  obtain ⟨D, hD, hcost⟩ := Odd.cost hν ht hC
  let Q := d * (2 * (d.factorial : ℝ)) * D * C
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨d * C * Q + 1, by positivity, ?_⟩
  filter_upwards [hcost, eventually_gt_atTop 0] with r hr hpos
  intro R o t ht' w hw hsup y hy hz P hp ho
  have hc := hr R o t ht' w hw hsup y hy hz
  have hΩ : move y (box (18*r)) ⊆ Pressure.volume R :=
    ((Finset.map_subset_map.mpr (box_subset (by omega : 18*r ≤ 128*r))).trans hy).trans
      ((Pressure.middle_subset R).trans (Pressure.left_subset R))
  let a := Positive.v R t + w
  let b := Positive.u R t
  have ha : 0 ≤ a := add_nonneg (Positive.v_nonneg _ ht'.le) hw
  have hb : 0 ≤ b := Positive.u_nonneg _ ht'.le
  let S := ∑ i ∈ region (Pressure.volume R) (move y (box (18*r))),
    Positive.U (Positive.W o) (a+b) b i
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Positive.U_nonneg o _ ht'.le _
  have hu := Report.unit_pos hν hpos
  have hword (i : Fin P.size) :
      |P.coeff i * Grid.read o t w y (P.term i).eval| ≤ C * (Q / Report.unit ν r * S) := by
    by_cases hi : P.coeff i = 0
    · rw [hi, zero_mul, abs_zero]
      positivity
    rw [abs_mul]
    exact mul_le_mul (hp.coeff i)
      (Odd.single hν hpos hC (first o) (last o) (Positive.W_nonneg R) ha hb
        hΩ hc _ (hp.term i) (ho i hi)) (abs_nonneg _) hC.le
  have he : Positive.u R t + Positive.v R t + w = a + b := by unfold a b; abel
  rw [he]
  change |Grid.read o t w y P.eval| ≤ (d * C * Q + 1) / Report.unit ν r * S
  have hsum : Grid.read o t w y P.eval =
      ∑ i, P.coeff i * Grid.read o t w y (P.term i).eval :=
    Grid.average_sum Finset.univ (Grid.continuous_tilted o t w) P.coeff
      (fun i σ => (P.term i).eval (QFTInfra.Lattice.MaximalCorrelation.translate y σ))
      (fun i => Grid.continuous_at_node y (P.term i).continuous)
  rw [hsum]
  refine (Odd.sum_abs_bound _ (fun i _ => hword i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ d * (C * (Q / Report.unit ν r * S)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.size) (by positivity)
    _ = d * C * Q / Report.unit ν r * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hu.le) hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
