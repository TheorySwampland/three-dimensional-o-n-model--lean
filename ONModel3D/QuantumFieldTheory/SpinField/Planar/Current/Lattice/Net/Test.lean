module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Step

/-!
# Square integrable tests and separated cubes

Square integrable functions are tested against bounded ones. Separated
cubes lie far outside each other, and a product over the cubes splits off
its first factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ} {F Z : Observable}

/-- The union of the cubes. -/
def inside (p : Fin m → Site) (r : ℕ) : Set Site := {x | ∃ i, x - p i ∈ box r}

/-- Square integrable functions. -/
structure IsTest (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Observable) : Prop where
  measurable : Measurable Z
  square : Integrable (fun σ => Z σ ^ 2) ν.toMeasure

theorem IsTest.memLp (h : IsTest ν Z) : MemLp Z 2 ν.toMeasure :=
  (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr h.square

theorem IsTest.integrable (h : IsTest ν Z) : Integrable Z ν.toMeasure :=
  h.memLp.integrable (by norm_num)

theorem IsTest.mul (h : IsTest ν Z) {X : Observable} (hX : IsUnit X) :
    IsTest ν (fun σ => Z σ * X σ) ∧
      ∫ σ, (Z σ * X σ) ^ 2 ∂ν.toMeasure ≤ ∫ σ, Z σ ^ 2 ∂ν.toMeasure := by
  have hle (σ : SpinConfiguration 2) : (Z σ * X σ) ^ 2 ≤ Z σ ^ 2 := by
    rw [mul_pow]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hX.bound σ) 2
    rw [sq_abs, one_pow] at h₁
    exact mul_le_of_le_one_right (sq_nonneg _) h₁
  have hm := (h.measurable.mul hX.measurable).pow_const 2
  have hi : Integrable (fun σ => (Z σ * X σ) ^ 2) ν.toMeasure :=
    h.square.mono hm.aestronglyMeasurable (.of_forall fun σ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      exact hle σ)
  exact ⟨⟨h.measurable.mul hX.measurable, hi⟩, integral_mono hi h.square hle⟩

/-- Cauchy's inequality for two square integrable functions. -/
theorem pairing_sqrt {G : Observable} (hG : IsTest ν G) (hZ : IsTest ν Z) :
    |∫ σ, G σ * Z σ ∂ν.toMeasure| ≤
      √(∫ σ, G σ ^ 2 ∂ν.toMeasure) * √(∫ σ, Z σ ^ 2 ∂ν.toMeasure) := by
  have hg : MemLp G (ENNReal.ofReal 2) ν.toMeasure := by simpa using hG.memLp
  have hz : MemLp Z (ENNReal.ofReal 2) ν.toMeasure := by simpa using hZ.memLp
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg hz
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine abs_integral_le_integral_abs.trans (le_trans (le_of_eq ?_) h)
  exact integral_congr_ae (.of_forall fun σ => abs_mul _ _)

theorem site_split {p : Fin (m + 1) → Site} :
    inside p r = {u | u - p 0 ∈ box r} ∪ inside (Fin.tail p) r := by
  ext u
  simp only [inside, Set.mem_ofPred_eq, Set.mem_union, Fin.exists_fin_succ, Fin.tail]

/-- A site cannot be near two centers. -/
theorem spread_apart {p : Fin m → Site} (hp : Spread p r) {i j : Fin m} (hij : i ≠ j) {a b : ℕ}
    (hab : a + b < 9 * r) {u : Site} (ha : u - p i ∈ box a) (hb : u - p j ∈ box b) : False := by
  have h₁ := mem_box_norm.mp ha
  have h₂ := mem_box_norm.mp hb
  have h₃ := hp i j hij
  have h₄ : dist (p i) (p j) ≤ ‖u - p j‖ + ‖u - p i‖ := by
    rw [dist_eq_norm, show p i - p j = (u - p j) - (u - p i) by abel]
    exact norm_sub_le _ _
  have h₅ : (a : ℝ) + b < 9 * r := by exact_mod_cast hab
  linarith

theorem spread_far {p : Fin (m + 1) → Site} (hp : Spread p r) (hr : 0 < r) :
    inside (Fin.tail p) r ⊆ far (p 0) r := fun _ ⟨i, hi⟩ hu =>
  spread_apart hp (Fin.succ_ne_zero i) (a := r) (b := 6 * r - 1) (by omega) hi hu

theorem spread_beyond {p : Fin (m + 1) → Site} (hp : Spread p r) (hr : 0 < r) :
    {u | u - p 0 ∈ box r} ⊆ beyond (Fin.tail p) r := fun _ hu i hi =>
  spread_apart hp (Fin.succ_ne_zero i) (a := 2 * r - 1) (b := r) (by omega) hi hu

theorem word_cons (p : Fin (m + 1) → Site) (X : Observable) (Y : Fin m → Observable)
    (σ : SpinConfiguration 2) :
    boxWord p (Fin.cons X Y) σ = X (shift (p 0) σ) * boxWord (Fin.tail p) Y σ :=
  Fin.prod_univ_succ _

theorem bounded_sum {ι : Type} (s : Finset ι) {X : ι → Observable}
    (h : ∀ i, IsBoundedObservable (X i)) : IsBoundedObservable fun σ => ∑ i ∈ s, X i σ := by
  choose M hM using fun i => (h i).2
  exact ⟨Finset.measurable_fun_sum _ fun i _ => (h i).1, ∑ i ∈ s, M i, fun σ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hM i σ)⟩

theorem bounded_sub {X Y : Observable} (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    IsBoundedObservable fun σ => X σ - Y σ := by
  obtain ⟨M, hM⟩ := hX.2
  obtain ⟨L, hL⟩ := hY.2
  exact ⟨hX.1.sub hY.1, M + L, fun σ => (abs_sub _ _).trans (add_le_add (hM σ) (hL σ))⟩

theorem bounded_shift {X : Observable} (hX : IsBoundedObservable X) (x : Site) :
    IsBoundedObservable fun σ => X (shift x σ) :=
  ⟨hX.1.comp (continuous_shift x).measurable, hX.2.choose, fun _ => hX.2.choose_spec _⟩

theorem word_bounded (p : Fin m → Site) {Y : Fin m → Observable} (hY : ∀ i, IsCube (Y i) r) :
    IsBoundedObservable (boxWord p Y) := by
  refine ⟨Finset.measurable_fun_prod _ fun i _ =>
    (hY i).unit.measurable.comp (continuous_shift (p i)).measurable, 1, fun σ => ?_⟩
  rw [boxWord, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => (hY i).unit.bound _

theorem IsTest.mul_integrable (h : IsTest ν Z) {X : Observable} (hX : IsBoundedObservable X) :
    Integrable (fun σ => Z σ * X σ) ν.toMeasure := by
  obtain ⟨M, hM⟩ := hX.2
  exact h.integrable.mul_bdd hX.1.aestronglyMeasurable (.of_forall hM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
