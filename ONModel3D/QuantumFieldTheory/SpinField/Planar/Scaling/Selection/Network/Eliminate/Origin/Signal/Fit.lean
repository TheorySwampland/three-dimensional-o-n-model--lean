module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Riesz
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite moment fitting by a bounded lattice observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

private theorem bounded_memLp {ν : ProbabilityMeasure Ω} {X : Observable}
    (hX : IsBoundedObservable X) : MemLp X 2 ν.toMeasure := by
  obtain ⟨C, hC⟩ := hX.2
  exact MemLp.of_bound hX.1.aestronglyMeasurable C
    (.of_forall fun σ => (Real.norm_eq_abs _).le.trans (hC σ))

private theorem gather {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (v : ι → E)
    {n : ℕ} (a : Fin n → ℝ) (b : Fin n → ι) :
    (∑ j, (∑ i, if b i = j then a i else 0) • v j) = ∑ i, a i • v (b i) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (b i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem fit {ν : ProbabilityMeasure Ω} {ι : Type} [Fintype ι]
    {P : Observable} {Y : ι → Observable} {B ε : ℝ}
    (hP : IsBoundedObservable P) (hY : ∀ j, IsBoundedObservable (Y j))
    (hB : 0 ≤ B) (he : 0 < ε)
    (h : ∀ a : ι → ℝ, |∫ σ, P σ * (∑ j, a j * Y j σ) ∂ν.toMeasure| ≤
        B * Cube.l2 ν.toMeasure (fun σ => ∑ j, a j * Y j σ) + ε * ‖a‖) :
    ∃ Z : Observable, IsBoundedObservable Z ∧ Cube.l2 ν.toMeasure Z ≤ 2 * B ∧
      ∀ j, |∫ σ, (P σ - Z σ) * Y j σ ∂ν.toMeasure| ≤ 2 * ε := by
  classical
  let L := Lp ℝ 2 ν.toMeasure
  let y (j : ι) : L := (bounded_memLp (hY j)).toLp (Y j)
  let H : Submodule ℝ L := Submodule.span ℝ (Set.range y)
  let : FiniteDimensional ℝ H := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let U (a : ι → ℝ) : Observable := fun σ => ∑ j, a j * Y j σ
  have hU_apply (a : ι → ℝ) : (∑ j, a j • Y j) = U a := by
    ext σ
    simp only [U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hU (a : ι → ℝ) : IsBoundedObservable (U a) := by
    rw [← hU_apply]
    exact IsBoundedObservable.finsetSum (fun j => a j • Y j)
      (fun j => (hY j).smul (a j)) Finset.univ
  have hsum (a : ι → ℝ) :
      (bounded_memLp (hU a)).toLp (U a) = ∑ j, a j • y j := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    symm
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    rw [← hU_apply]
    exact eventuallyEq_sum fun j _ =>
      (Lp.coeFn_smul (a j) (y j)).trans
        ((bounded_memLp (hY j)).coeFn_toLp.mono fun σ hσ =>
          congrArg (a j * ·) hσ)
  let m (j : ι) : ℝ := ∫ σ, P σ * Y j σ ∂ν.toMeasure
  have hm (a : ι → ℝ) :
      (∑ j, a j * m j) = ∫ σ, P σ * U a σ ∂ν.toMeasure := by
    have hi : ∀ j ∈ (Finset.univ : Finset ι), Integrable
        (fun σ => a j * (P σ * Y j σ)) ν.toMeasure := fun j _ =>
      ((hP.mul (hY j)).integrable ν).const_mul _
    simp only [m, ← integral_const_mul, ← integral_finsetSum _ hi]
    apply integral_congr_ae
    exact .of_forall fun σ => by
      simp only [U, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  let yH (j : ι) : H := ⟨y j, Submodule.subset_span (Set.mem_range_self j)⟩
  let E := WithLp 2 (H × EuclideanSpace ℝ ι)
  let x (j : ι) : E := WithLp.toLp 2 (B • yH j, ε • EuclideanSpace.single j 1)
  have estimate (a : ι → ℝ) :
      |∑ j, a j * m j| ≤ 2 * ‖∑ j, a j • x j‖ := by
    let q : E := ∑ j, a j • x j
    have hfirst : q.fst = B • ∑ j, a j • yH j := by
      change WithLp.fstL 2 ℝ H (EuclideanSpace ℝ ι) q = _
      simp only [q, map_sum, map_smul, x]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        change a j • (B • yH j) = B • (a j • yH j)
        exact smul_comm _ _ _
    have hsecond (j : ι) : q.snd j = ε * a j := by
      change EuclideanSpace.proj j (WithLp.sndL 2 ℝ H (EuclideanSpace ℝ ι) q) = _
      simp only [q, map_sum, map_smul, x]
      change (∑ i, a i * (ε * EuclideanSpace.single i (1 : ℝ) j)) = _
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        simp [hij]
      · simp
    have hnorm : B * Cube.l2 ν.toMeasure (U a) ≤ ‖q‖ := by
      have hq := WithLp.norm_fst_le H q
      rw [hfirst, norm_smul, Real.norm_of_nonneg hB] at hq
      rw [Cube.l2_eq_norm (bounded_memLp (hU a)), hsum]
      have hcoe : (∑ j, a j • yH j : H).val = ∑ j, a j • y j := by
        change H.subtype _ = _
        rw [map_sum]
        rfl
      rw [← hcoe]
      exact hq
    have herror : ε * ‖a‖ ≤ ‖q‖ := by
      rw [← Real.norm_of_nonneg he.le, ← norm_smul]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2
      intro j
      change ‖ε * a j‖ ≤ ‖q‖
      rw [← hsecond]
      exact (PiLp.norm_apply_le q.snd j).trans (WithLp.norm_snd_le H q)
    rw [hm]
    exact (h a).trans (by dsimp [q] at hnorm herror; linarith)
  have hr (n : ℕ) (a : Fin n → ℝ) (b : Fin n → ι) :
      (∑ i, a i * m (b i)) ^ 2 ≤ 4 * ‖∑ i, a i • x (b i)‖ ^ 2 := by
    have hh := estimate (fun j => ∑ i, if b i = j then a i else 0)
    have hscalar := gather m a b
    simp only [smul_eq_mul] at hscalar
    rw [hscalar, gather x] at hh
    have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hh
    rw [sq_abs, mul_pow] at hs
    norm_num at hs ⊢
    exact hs
  obtain ⟨z, hz, hmatch⟩ :=
    Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart.riesz x m
      (by norm_num : (0 : ℝ) ≤ 4) hr
  have hz₂ : ‖z‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by
    norm_num
    exact hz)
  let zL : L := (B • z.fst : H).val
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)
    (v := y) (x := zL)).1 (B • z.fst : H).property
  have hto : (bounded_memLp (hU a)).toLp (U a) = zL := (hsum a).trans ha
  refine ⟨U a, hU a, ?_, fun j => ?_⟩
  · rw [Cube.l2_eq_norm (bounded_memLp (hU a)), hto]
    change ‖B • z.fst‖ ≤ 2 * B
    rw [norm_smul, Real.norm_of_nonneg hB, mul_comm 2 B]
    exact mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le H z).trans hz₂) hB
  · have hmoment : (∫ σ, U a σ * Y j σ ∂ν.toMeasure) = ⟪zL, y j⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      have hae : ⇑zL =ᵐ[ν.toMeasure] U a := hto ▸ MemLp.coeFn_toLp _
      filter_upwards [hae, (bounded_memLp (hY j)).coeFn_toLp] with σ hσ hYσ
      rw [Real.inner_apply, hσ, hYσ, mul_comm]
    have hdot : ⟪zL, y j⟫_ℝ + ε * z.snd j = m j := by
      have hj := hmatch j
      rw [WithLp.prod_inner_apply] at hj
      change ⟪z.fst, B • yH j⟫_ℝ + ⟪z.snd, ε • EuclideanSpace.single j 1⟫_ℝ = m j at hj
      rw [real_inner_smul_right z.fst, real_inner_smul_right z.snd,
        EuclideanSpace.inner_single_right] at hj
      rw [show ⟪zL, y j⟫_ℝ = B * ⟪z.fst, yH j⟫_ℝ from real_inner_smul_left _ _ _]
      simpa using hj
    have hd : |m j - ⟪zL, y j⟫_ℝ| ≤ 2 * ε := by
      rw [show m j - ⟪zL, y j⟫_ℝ = ε * z.snd j by linarith,
        abs_mul, abs_of_nonneg he.le, ← Real.norm_eq_abs, mul_comm 2 ε]
      exact mul_le_mul_of_nonneg_left
        (((PiLp.norm_apply_le z.snd j).trans (WithLp.norm_snd_le H z)).trans hz₂) he.le
    simpa only [sub_mul, integral_sub ((hP.mul (hY j)).integrable ν)
      (((hU a).mul (hY j)).integrable ν), m, hmoment] using hd
