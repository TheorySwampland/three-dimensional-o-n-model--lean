module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Layer
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Result
import Mathlib.Tactic

/-! The opposite-layer separation input from bulk concentration and the even-prism flow bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter Direction
open Cylinder.Periodic (T slice law)
open PhaseDiagram (torusMean)
open Separation (bad Tail measurable_bad)

variable {n : ℕ} [NeZero n] {N L : ℕ+} {β m t : ℝ} {r : ℕ}

theorem bad_le (N : ℕ+) (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (hm : 0 < m) (ht : 0 ≤ t) (q : ℕ) :
    (law N L β n).real (Periodic.read q ⁻¹' bad N L (m/2) t) ≤
      (law N L β n).real {σ | ‖torusMean σ‖ < m} +
        2 * N.val * Real.exp (-(β * L.val ^ 2 / (6 * n * N.val ^ 2)) * (m/2) ^ 2) +
        2 * N.val * Real.exp (-(β * L.val ^ 2 / (6 * n * N.val ^ 2)) * t ^ 2) := by
  let S : Set (T n L → Spin N) := {σ | ‖torusMean σ‖ < m}
  let U : Set (T n L → Spin N) := {σ | m/2 ≤ ‖layerMean (slice 0 σ) - torusMean σ‖}
  let V : Set (T n L → Spin N) := {σ |
    t ≤ ‖layerMean (slice 0 σ) - layerMean (slice q σ)‖}
  have hsub : Periodic.read q ⁻¹' bad N L (m/2) t ⊆ S ∪ U ∪ V := by
    intro σ hσ
    rcases hσ with hσ | hσ
    · change ‖layerMean (slice 0 σ)‖ < m/2 at hσ
      refine Or.inl (or_iff_not_imp_left.mpr fun hs => ?_)
      change ¬ ‖torusMean σ‖ < m at hs
      change m/2 ≤ ‖layerMean (slice 0 σ) - torusMean σ‖
      rw [norm_sub_rev]
      exact le_trans (by linarith) (norm_sub_norm_le _ _)
    · exact Or.inr hσ
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ (between L N hβ hn hL 0 q ht)))
  exact (measureReal_union_le _ _).trans
    (add_le_add le_rfl (whole L N hβ hn hL 0 (half_pos hm).le))

theorem fixed {a b l : ℝ} (ha : 0 < a) (hb : 4*a ≤ b) (hl : 0 ≤ l)
    (ht : 0 ≤ t) (ht' : t ≤ 2) :
    Real.exp (-b * l) ≤ Real.exp (-a * l * t ^ 2) := by
  have hsq : t ^ 2 ≤ 4 := by nlinarith
  have h : t ^ 2 * a ≤ b := (mul_le_mul_of_nonneg_right hsq ha.le).trans hb
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h hl])

theorem tail (hβ : 0 < β) (hr : 0 < r) (h : Bulk N β r) : Tail N β r := by
  obtain ⟨A,hA,b,hb,m,hm,hbulk⟩ := h
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  let d : ℝ := β / (6 * r * N.val ^ 2)
  let a := min (b/4) (min d (d * (m/2)^2 / 4))
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < a := by unfold a; positivity
  have hab : 4 * a ≤ b := by linarith [show a ≤ b/4 from min_le_left _ _]
  have had : a ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have ham : 4 * a ≤ d * (m/2)^2 := by
    linarith [show a ≤ d * (m/2)^2 / 4 from (min_le_right _ _).trans (min_le_right _ _)]
  refine ⟨A + 2*N.val + 2*N.val, by positivity, a, ha, m/2, half_pos hm, ?_⟩
  filter_upwards [hbulk, Shape.even] with L hB hL
  intro t ht ht'
  have hL' : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  let n := r * L.val
  have : NeZero n := ⟨(Nat.mul_pos hr L.pos).ne'⟩
  have he : β * L.val ^ 2 / (6 * (n : ℝ) * N.val ^ 2) = d * L.val := by
    unfold n d
    rw [Nat.cast_mul]
    field_simp
  rw [← Periodic.event_opposite hβ.le hL hr (show n = r * L.val from rfl) (measurable_bad _ _ _ _)]
  refine (bad_le N hβ (hL.mul_left r) hL hm ht _).trans ?_
  rw [he, add_mul, add_mul]
  refine add_le_add (add_le_add ((hB n rfl).trans
    (mul_le_mul_of_nonneg_left (fixed ha hab hL'.le ht ht') hA.le)) ?_) ?_
  · rw [show -(d * L.val) * (m/2)^2 = -(d * (m/2)^2) * L.val by ring]
    exact mul_le_mul_of_nonneg_left (fixed ha ham hL'.le ht ht') (by positivity)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg had) hL'.le)
      (sq_nonneg _)


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
