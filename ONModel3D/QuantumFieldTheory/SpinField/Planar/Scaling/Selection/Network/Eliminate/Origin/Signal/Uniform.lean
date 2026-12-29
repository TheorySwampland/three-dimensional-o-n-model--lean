module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Fit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A finite table of lattice moments admits one coefficient-uniform bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)

local notation "Ω" => SpinConfiguration 2

private theorem norm_combination_le {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ι → E) (a : ι → ℝ) :
    ‖Fintype.linearCombination ℝ v a‖ ≤ (∑ j, ‖v j‖) * ‖a‖ := by
  rw [Fintype.linearCombination_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a j) (norm_nonneg _)

theorem uniform {ν : ProbabilityMeasure Ω} {ι : Type} [Fintype ι]
    {X : ℕ → Observable} {P : ℕ → ι → Observable} {B : ℝ}
    (hX : ∀ i, IsBoundedObservable (X i)) (hP : ∀ i j, IsBoundedObservable (P i j))
    (hL : ∀ j, ∃ L : ℝ, ∀ᶠ i in atTop, Cube.l2 ν.toMeasure (P i j) ≤ L)
    (hB : 0 ≤ B)
    (h : ∀ (a : ι → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
      |∫ σ, X i σ * (∑ j, a j * P i j σ) ∂ν.toMeasure| ≤
        B * Cube.l2 ν.toMeasure (fun σ => ∑ j, a j * P i j σ) + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ a : ι → ℝ,
      |∫ σ, X i σ * (∑ j, a j * P i j σ) ∂ν.toMeasure| ≤
        B * Cube.l2 ν.toMeasure (fun σ => ∑ j, a j * P i j σ) + ε * ‖a‖ := by
  classical
  let y (i : ℕ) (j : ι) : Lp ℝ 2 ν.toMeasure := (bounded_memLp (hP i j)).toLp (P i j)
  let m (i : ℕ) (j : ι) : ℝ := ∫ σ, X i σ * P i j σ ∂ν.toMeasure
  let A (i : ℕ) := Fintype.linearCombination ℝ (y i)
  let M (i : ℕ) := Fintype.linearCombination ℝ (m i)
  let U (i : ℕ) (a : ι → ℝ) : Observable := fun σ => ∑ j, a j * P i j σ
  have hU_apply (i : ℕ) (a : ι → ℝ) : (∑ j, a j • P i j) = U i a := by
    ext σ
    simp only [U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hU (i : ℕ) (a : ι → ℝ) : IsBoundedObservable (U i a) := by
    rw [← hU_apply]
    exact IsBoundedObservable.finsetSum (fun j => a j • P i j)
      (fun j => (hP i j).smul (a j)) Finset.univ
  have hA (i : ℕ) (a : ι → ℝ) : Cube.l2 ν.toMeasure (U i a) = ‖A i a‖ := by
    rw [Cube.l2_eq_norm (bounded_memLp (hU i a))]
    congr 1
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    symm
    change ⇑(Fintype.linearCombination ℝ (y i) a) =ᵐ[ν.toMeasure] U i a
    rw [Fintype.linearCombination_apply, ← hU_apply]
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ => ?_)
    exact (Lp.coeFn_smul (a j) (y i j)).trans
      ((bounded_memLp (hP i j)).coeFn_toLp.mono fun σ hσ =>
        congrArg (a j * ·) hσ)
  have hM (i : ℕ) (a : ι → ℝ) : M i a = ∫ σ, X i σ * U i a σ ∂ν.toMeasure := by
    have hi : ∀ j ∈ (Finset.univ : Finset ι), Integrable
        (fun σ => a j * (X i σ * P i j σ)) ν.toMeasure := fun j _ =>
      (((hX i).mul (hP i j)).integrable ν).const_mul _
    change Fintype.linearCombination ℝ (m i) a = _
    simp only [Fintype.linearCombination_apply, smul_eq_mul, m, ← integral_const_mul,
      ← integral_finsetSum _ hi]
    apply integral_congr_ae
    exact .of_forall fun σ => by
      simp only [U, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have ht (a : ι → ℝ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, ‖M i a‖ ≤ B * ‖A i a‖ + ε := by
    filter_upwards [h a ε he] with i hi
    simpa only [Real.norm_eq_abs, hM, ← hA, U] using hi
  choose L hL using hL
  let l (j : ι) := max 0 (L j)
  let C := ∑ j, l j
  let D := ∑ j, (B * l j + 1)
  have hl (j : ι) : 0 ≤ l j := le_max_left _ _
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hl j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg hB (hl j)) zero_le_one
  have hy : ∀ᶠ i in atTop, ∀ j, ‖y i j‖ ≤ l j := eventually_all.mpr fun j => by
    filter_upwards [hL j] with i hi
    exact ((Cube.l2_eq_norm (bounded_memLp (hP i j))).symm.le.trans hi).trans (le_max_right _ _)
  have hm : ∀ᶠ i in atTop, ∀ j, ‖m i j‖ ≤ B * l j + 1 := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [hy, ht (Pi.single j 1) 1 one_pos] with i hi hj
    have : ‖m i j‖ ≤ B * ‖y i j‖ + 1 := by
      simpa [M, A] using hj
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_left (hi j) hB) le_rfl)
  have hnorm : ∀ᶠ i in atTop, ∀ a, ‖A i a‖ ≤ C * ‖a‖ ∧ ‖M i a‖ ≤ D * ‖a‖ := by
    filter_upwards [hy, hm] with i hiy him a
    exact ⟨(norm_combination_le _ _).trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun j _ => hiy j) (norm_nonneg _)),
      (norm_combination_le _ _).trans (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun j _ => him j) (norm_nonneg _))⟩
  intro ε he
  let K := D + B * C
  have hK : 0 ≤ K := add_nonneg hD (mul_nonneg hB hC)
  let δ := (ε / 2) / (K + 1)
  have hδ : 0 < δ := div_pos (half_pos he) (by positivity)
  obtain ⟨T, _, hT, hcover⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) 1).finite_cover_balls hδ
  have hcenters : ∀ᶠ i in atTop, ∀ b ∈ T, ‖M i b‖ ≤ B * ‖A i b‖ + ε / 2 :=
    hT.eventually_all.mpr fun b _ => ht b (ε / 2) (half_pos he)
  filter_upwards [hnorm, hcenters] with i hni hci a
  have hball (v : ι → ℝ) (hv : ‖v‖ ≤ 1) : ‖M i v‖ ≤ B * ‖A i v‖ + ε := by
    have hv' := hcover (show v ∈ Metric.closedBall (0 : ι → ℝ) 1 by simpa using hv)
    obtain ⟨b, hb, hvb⟩ := Set.mem_iUnion₂.mp hv'
    have hd : ‖v - b‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hvb
    have hdm := norm_sub_norm_le (M i v) (M i b)
    have hda := norm_sub_norm_le (A i b) (A i v)
    rw [← map_sub] at hdm
    rw [norm_sub_rev (A i b) (A i v), ← map_sub] at hda
    have ha' := (hni (v - b)).1.trans (mul_le_mul_of_nonneg_left hd.le hC)
    have hm' := (hni (v - b)).2.trans (mul_le_mul_of_nonneg_left hd.le hD)
    have hda' := mul_le_mul_of_nonneg_left (hda.trans ha') hB
    have hsmall : K * δ ≤ ε / 2 := by
      have hh : (K + 1) * δ = ε / 2 := by
        rw [mul_comm, div_mul_cancel₀ _ (by positivity : (K + 1) ≠ 0)]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq hh
    have hsmall' : D * δ + B * (C * δ) ≤ ε / 2 := by
      simpa only [K, add_mul, mul_assoc] using hsmall
    linarith only [hdm, hm', hda', hci b hb, hsmall']
  rw [← hM, hA, ← Real.norm_eq_abs]
  by_cases ha : a = 0
  · simp [ha]
  let b := ‖a‖⁻¹ • a
  have hb : ‖b‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hba : ‖a‖ • b = a := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]
  have hhom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : (ι → ℝ) →ₗ[ℝ] E) : ‖F a‖ = ‖a‖ * ‖F b‖ := by
    calc
      ‖F a‖ = ‖F (‖a‖ • b)‖ := congrArg (fun z => ‖F z‖) hba.symm
      _ = _ := by rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  rw [hhom (M i), hhom (A i)]
  exact (mul_le_mul_of_nonneg_left (hball b hb.le) (norm_nonneg a)).trans_eq (by ring)
