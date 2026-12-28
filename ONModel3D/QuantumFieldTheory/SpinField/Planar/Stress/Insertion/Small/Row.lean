module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Order

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Ordered integration of the pure magnetic weight. The first coordinate
pays at most the usual row cost. The last one pays exactly its mass. -/

open Finset

variable {n N : ℕ} {Δ : ℝ}

theorem vertex_sum (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (k : Fin n) :
    magneticVertex Δ e y k = 1 + ∑ j, if e k < e j then radius (y k - y j)^(-2*Δ) else 0 := by
  rw [magneticVertex, Finset.sum_filter]

theorem magnetic_cons (Δ : ℝ) (z : Point 2) (y : Config 2 n) :
    magneticWeight Δ 1 (Fin.cons z y) =
      (1 + ∑ j, radius (z - y j) ^ (-2*Δ)) * magneticWeight Δ 1 y := by
  unfold magneticWeight
  rw [Fin.prod_univ_succ]
  simp only [vertex_sum, Equiv.Perm.one_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero, ite_true, ite_false, zero_add]
  rfl

theorem magnetic_cons_le (Δ : ℝ) (p : Point 2 × Config 2 n) :
    magneticWeight Δ 1 (Fin.cons p.1 p.2) ≤
      orderedRow Δ 0 p.2 p.1 * magneticWeight Δ 1 p.2 := by
  rw [magnetic_cons]
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (le_add_of_nonneg_right (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) _)
    (magneticWeight_nonneg _ _ _)

theorem magnetic_product_integrable (hn : n ≤ N)
    (ρ : Fin n → Measure (Point 2)) [∀ i, IsFiniteMeasure (ρ i)]
    (M : Fin n → ℝ) (hc : ∀ i, OrderedControl Δ (ρ i) (M i)) :
    Integrable (magneticWeight Δ 1) (Measure.pi ρ) := by
  apply (orderedWeight_product 0 hn ρ M hc).1.mono'
    (magneticWeight_measurable _ _).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (magneticWeight_nonneg _ _ _)]
  exact magneticWeight_le_ordered _ _ _ _

theorem peel (hn : n+1 ≤ N) (ρ : Fin (n+1) → Measure (Point 2))
    [∀ i, IsFiniteMeasure (ρ i)] (M : Fin (n+1) → ℝ)
    (hc : ∀ i, OrderedControl Δ (ρ i) (M i)) :
    (∫ y, magneticWeight Δ 1 y ∂Measure.pi ρ) ≤ ((N:ℝ)+2) * M 0 *
      ∫ y, magneticWeight Δ 1 y ∂Measure.pi (fun j : Fin n => ρ j.succ) := by
  let ν := fun i : Fin n => ρ i.succ
  have : ∀ i, IsFiniteMeasure (ν i) := fun i => inferInstanceAs (IsFiniteMeasure (ρ i.succ))
  have hn' : n ≤ N := (Nat.le_succ _).trans hn
  have hi := magnetic_product_integrable hn' ν (fun i => M i.succ) (fun i => hc _)
  let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  have he : MeasurePreserving π ((ρ 0).prod (Measure.pi ν)) (Measure.pi ρ) :=
    (measurePreserving_piFinSuccAbove ρ 0).symm
  have hπ (p : Point 2 × Config 2 n) : π p = Fin.cons p.1 p.2 := by
    simp only [π, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero']
  have hf := (he.integrable_comp (magneticWeight_measurable Δ 1).aestronglyMeasurable).mpr
    (magnetic_product_integrable hn ρ M hc)
  change Integrable (fun p => magneticWeight Δ 1 (π p)) ((ρ 0).prod (Measure.pi ν)) at hf
  rw [← he.integral_comp' (magneticWeight Δ 1), integral_prod_symm _ hf, ← integral_const_mul]
  refine integral_mono_ae hf.integral_prod_right (hi.const_mul _) ?_

  filter_upwards [((integrable_prod_iff' hf.aestronglyMeasurable).mp hf).1] with y hy
  have hr := (hc 0).row hn' 0 y
  refine (integral_mono hy (hr.1.mul_const (magneticWeight Δ 1 y)) ?_).trans ?_
  · intro p
    simp only [hπ]
    exact magnetic_cons_le Δ (p,y)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hr.2 (magneticWeight_nonneg _ _ _)

theorem last_bound (hn : n+1 ≤ N) (ρ : Fin (n+1) → Measure (Point 2))
    [∀ i, IsFiniteMeasure (ρ i)] (M : Fin (n+1) → ℝ)
    (hc : ∀ i, OrderedControl Δ (ρ i) (M i)) :
    (∫ y, magneticWeight Δ 1 y ∂Measure.pi ρ) ≤
      ∏ i, if i = Fin.last n then (ρ i).real Set.univ else ((N:ℝ)+2) * M i := by
  induction n with
  | zero =>
    have h1 (y : Config 2 1) : magneticWeight Δ 1 y = 1 := by
      simp [magneticWeight, magneticVertex, Finset.sum_filter]
    simp only [h1, Fin.last_zero, integral_const, smul_eq_mul,
      mul_one]
    simp [measureReal_def, Measure.pi_univ]
  | succ n ih =>
    let ν := fun i : Fin (n+1) => ρ i.succ
    have : ∀ i, IsFiniteMeasure (ν i) := fun i =>
      inferInstanceAs (IsFiniteMeasure (ρ i.succ))
    have hb := ih (by omega) ν (fun i => M i.succ) (fun i => hc _)
    refine (peel hn ρ M hc).trans ?_
    rw [Fin.prod_univ_succ]

    simp only [← Fin.succ_last, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero _),
      ite_false]
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (hc 0).nonneg)

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
