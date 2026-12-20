module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BlockFourth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PositiveSquare

/-! Pair readings with arbitrary complex lattice coefficients. Four
insertions need not be distinct and may have unrelated labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

def spinPolynomial (S : Finset Site) (l : Fin n → Fin N) (w : (Fin n → Site) → ℂ)
    (σ : SpinConfiguration N) : ℂ :=
  ∑ z : Fin n → ↥S, ((∏ i, (σ (z i).val).val (l i) : ℝ) : ℂ) * w (fun i => (z i).val)

theorem continuous_spinPolynomial (S : Finset Site) (l : Fin n → Fin N)
    (w : (Fin n → Site) → ℂ) : Continuous (spinPolynomial S l w) :=
  continuous_finsetSum _ fun z _ => (Complex.continuous_ofReal.comp
    (continuous_spinProduct l (fun i => (z i).val))).mul_const _

theorem HasPositiveSpinMoments.polynomial_le (hp : HasPositiveSpinMoments ν)
    (S : Finset Site) (l : Fin n → Fin N) (w : (Fin n → Site) → ℂ)
    (c : Site → ℝ) (D : ℝ) (hw : ∀ z, ‖w z‖ ≤ (∏ i, c (z i)) * D) :
    meanSquare ν (spinPolynomial S l w) ≤ D^2 *
      ∫ σ, (∏ i, weightedSpin S c σ (l i))^2 ∂ν.toMeasure := by
  let X (z : Fin n → ↥S) (σ : SpinConfiguration N) := ∏ i, (σ (z i).val).val (l i)
  let d (z : Fin n → ↥S) := (∏ i, c (z i).val) * D
  have hx (z) : Continuous (X z) := continuous_spinProduct l _
  have hi (z y) : 0 ≤ ∫ σ, X z σ * X y σ ∂ν.toMeasure := by
    simpa only [spinMoment,Fin.prod_univ_add,Fin.append_left,Fin.append_right,X] using
      hp (n+n) (Fin.append l l) (Fin.append (fun i => (z i).val) (fun i => (y i).val))
  have ht (σ : SpinConfiguration N) :
      ∑ z, X z σ * d z = D * ∏ i, weightedSpin S c σ (l i) := by
    have hs (i) : weightedSpin S c σ (l i) =
        ∑ x : ↥S, c x.val * (σ x.val).val (l i) := by
      rw [weightedSpin_apply]
      exact (Finset.sum_coe_sort S (fun x => c x * (σ x).val (l i))).symm
    simp only [hs,Fintype.prod_sum,Finset.mul_sum,Finset.prod_mul_distrib,X,d]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine (meanSquare_dominated ν X hx hi (fun z => w fun i => (z i).val) d
    (fun _ => hw _)).trans_eq ?_
  simp only [ht,mul_pow,integral_const_mul]

theorem HasComponentPressure.pairPolynomial_le (he : HasComponentPressure ν)
    (hp : HasPositiveSpinMoments ν) (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν)
    (S : Finset Site) (l : Fin 2 → Fin N) (w : (Fin 2 → Site) → ℂ)
    (c : Site → ℝ) (D : ℝ) (hw : ∀ z, ‖w z‖ ≤ c (z 0) * c (z 1) * D)
    (hc : ∀ x, 0 ≤ c x) {B : ℝ} (hB : 0 ≤ B) (hb : spinForm ν S c ≤ B) :
    meanSquare ν (spinPolynomial S l w) ≤ D^2 * (fourthConstant * B^2) := by
  refine (hp.polynomial_le S l w c D (by simpa only [Fin.prod_univ_two] using hw)).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let X (i : Fin 2) (σ : SpinConfiguration N) := weightedSpin S c σ (l i)
  have hx (i) : Continuous (X i) := continuous_weightedSpin_apply _ _ _ _
  have hi (i) : Integrable (fun σ => X i σ ^ 4) ν.toMeasure :=
    ((hx i).pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 := (((hx 0).mul (hx 1)).pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  simp only [Fin.prod_univ_two]
  change (∫ σ, (X 0 σ * X 1 σ)^2 ∂ν.toMeasure) ≤ _
  have hh := integral_mono h2 (((hi 0).add (hi 1)).div_const 2)
    (show ∀ σ, (X 0 σ * X 1 σ)^2 ≤ (X 0 σ ^ 4 + X 1 σ ^ 4) / 2 from
      fun σ => by nlinarith [sq_nonneg (X 0 σ ^ 2 - X 1 σ ^ 2)])
  change (∫ σ, (X 0 σ * X 1 σ)^2 ∂ν.toMeasure) ≤
    ∫ σ, (X 0 σ ^ 4 + X 1 σ ^ 4) / 2 ∂ν.toMeasure at hh
  rw [integral_div,integral_add (hi 0) (hi 1)] at hh
  refine hh.trans ?_
  have hu (i : Fin 2) : (∫ σ, X i σ ^ 4 ∂ν.toMeasure) ≤ fourthConstant * B^2 :=
    he.fourth_le ht hs hc hB hb (l i)
  linarith only [hu 0,hu 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
