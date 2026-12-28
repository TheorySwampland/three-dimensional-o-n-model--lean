module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ordered
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integration of the ordered magnetic majorant. Each earlier coordinate uses
one finite measure. Its integral bound does not depend on the positions of the
remaining coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion

variable {n N : ℕ} {Δ : ℝ}

/-- The first factor after placing one new point before a magnetic word. -/
def orderedRow (Δ : ℝ) (x : Point 2) (y : Config 2 n) (z : Point 2) : ℝ :=
  1 + radius (z - x) ^ (-Δ) + ∑ i, radius (z - y i) ^ (-2*Δ)

theorem orderedWeight_cons (Δ : ℝ) (x z : Point 2) (y : Config 2 n) :
    orderedWeight Δ x (Fin.cons z y) = orderedRow Δ x y z * orderedWeight Δ x y := by
  unfold orderedWeight orderedRow
  rw [Fin.prod_univ_succ]
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero, ite_true, ite_false, zero_add]

theorem orderedWeight_fixed (Δ : ℝ) (x : Point 2) (n : ℕ) :
    Measurable (orderedWeight Δ x (n := n)) :=
  by
    have hr : Measurable (radius : Point 2 → ℝ) := Geometry.continuous_radius.measurable
    unfold orderedWeight
    fun_prop

/-- A common bound for the volume and the translated one- and two-leg singularities. -/
structure OrderedControl (Δ : ℝ) (ρ : Measure (Point 2)) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  mass : ρ.real Set.univ ≤ M
  center : ∀ p : Point 2, Integrable (fun z => radius (z-p) ^ (-Δ)) ρ ∧
    (∫ z, radius (z-p) ^ (-Δ) ∂ρ) ≤ M
  pair : ∀ p : Point 2, Integrable (fun z => radius (z-p) ^ (-2*Δ)) ρ ∧
    (∫ z, radius (z-p) ^ (-2*Δ) ∂ρ) ≤ M

theorem OrderedControl.row {ρ : Measure (Point 2)} [IsFiniteMeasure ρ] {M : ℝ}
    (hc : OrderedControl Δ ρ M) (hn : n ≤ N) (x : Point 2) (y : Config 2 n) :
    Integrable (orderedRow Δ x y) ρ ∧
      (∫ z, orderedRow Δ x y z ∂ρ) ≤ ((N:ℝ)+2) * M := by
  have h₁ := integrable_const (μ := ρ) (1:ℝ)
  have h₂ := (hc.center x).1
  have h₃ := integrable_finsetSum Finset.univ fun i _ => (hc.pair (y i)).1
  have h₄ : Integrable (fun z => 1 + radius (z-x) ^ (-Δ)) ρ := h₁.add h₂
  refine ⟨h₄.add h₃, ?_⟩
  simp only [orderedRow]
  rw [integral_add h₄ h₃, integral_add h₁ h₂, integral_const, smul_eq_mul,
    mul_one, integral_finsetSum _ fun i _ => (hc.pair (y i)).1]
  refine (add_le_add (add_le_add hc.mass (hc.center x).2)
    (Finset.sum_le_sum (fun i _ => (hc.pair (y i)).2))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ N from by exact_mod_cast hn) hc.nonneg
  linarith

private theorem cons_integral {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]
    {ν : Measure (Config 2 n)} [SFinite ν] {M : ℝ} (hc : OrderedControl Δ ρ M)
    (hn : n ≤ N) (x : Point 2) (hi : Integrable (orderedWeight Δ x) ν) :
    let F := fun p : Point 2 × Config 2 n => orderedWeight Δ x (Fin.cons p.1 p.2)
    Integrable F (ρ.prod ν) ∧
      (∫ p, F p ∂ρ.prod ν) ≤ (((N:ℝ)+2) * M) * ∫ y, orderedWeight Δ x y ∂ν := by
  intro F
  have hcont : Continuous (fun p : Point 2 × Config 2 n =>
      (Fin.cons p.1 p.2 : Config 2 (n+1))) :=
    continuous_fst.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_snd
  have hmeas : Measurable F := (orderedWeight_fixed Δ x (n+1)).comp hcont.measurable
  have hnorm (z : Point 2) (y : Config 2 n) : ‖F (z,y)‖ = F (z,y) :=
    Real.norm_of_nonneg (orderedWeight_nonneg _ _ _)
  have hfi (y : Config 2 n) : Integrable (fun z => F (z,y)) ρ := by
    simp only [F, orderedWeight_cons]
    exact (hc.row hn x y).1.mul_const _
  have hb (y : Config 2 n) :
      (∫ z, F (z,y) ∂ρ) ≤ (((N:ℝ)+2)*M) * orderedWeight Δ x y := by
    simp only [F, orderedWeight_cons, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hc.row hn x y).2 (orderedWeight_nonneg _ _ _)
  have hF : Integrable F (ρ.prod ν) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hfi, ?_⟩
    simp only [hnorm]
    refine (hi.const_mul (((N:ℝ)+2)*M)).mono'
      (hmeas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => orderedWeight_nonneg _ _ _)]
    exact hb y
  refine ⟨hF, ?_⟩
  rw [integral_prod_symm F hF, ← integral_const_mul]
  exact integral_mono hF.integral_prod_right (hi.const_mul _) hb

/-- Uniform estimate for arbitrary finite measures, allowing a different spatial
localization in each magnetic slot. -/
theorem orderedWeight_product (x : Point 2) (hn : n ≤ N)
    (ρ : Fin n → Measure (Point 2)) [∀ i, IsFiniteMeasure (ρ i)]
    (M : Fin n → ℝ) (hc : ∀ i, OrderedControl Δ (ρ i) (M i)) :
    Integrable (orderedWeight Δ x) (Measure.pi ρ) ∧
      (∫ y, orderedWeight Δ x y ∂Measure.pi ρ) ≤ ∏ i, (((N:ℝ)+2) * M i) := by
  induction n with
  | zero =>
    simp [orderedWeight, integral_const, measureReal_def]
  | succ n ih =>
    let ρ' : Fin n → Measure (Point 2) := fun i => ρ i.succ
    let M' : Fin n → ℝ := fun i => M i.succ
    have : ∀ i, IsFiniteMeasure (ρ' i) := fun i => inferInstanceAs (IsFiniteMeasure (ρ i.succ))
    have hn' : n ≤ N := (Nat.le_succ _).trans hn
    obtain ⟨hi, hb⟩ := ih hn' ρ' M' (fun i => hc _)
    let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
    have he : MeasurePreserving π ((ρ 0).prod (Measure.pi ρ')) (Measure.pi ρ) :=
      (measurePreserving_piFinSuccAbove ρ 0).symm
    have hπ (p : Point 2 × Config 2 n) : π p = Fin.cons p.1 p.2 := by
      simp only [π, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero']
    obtain ⟨hi', hb'⟩ := cons_integral (hc 0) hn' x hi
    constructor
    · apply (he.integrable_comp (orderedWeight_fixed Δ x _).aestronglyMeasurable).mp
      simpa only [Function.comp_def, hπ] using hi'
    rw [← he.integral_comp' (orderedWeight Δ x), Fin.prod_univ_succ]
    simp only [hπ]
    exact hb'.trans (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (by positivity) (hc 0).nonneg))

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
