module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Bond
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondLaw
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Joint identification of the projection and the full nearest-neighbor
inner products. Normalize a strictly positive projected weight, use the
bond Laplace tests, and subtract a constant to allow signed test functions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Activation (Record pr continuous_pr)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem weighted_bond_eq (hβ : 0 < β) (H : C(Record i j,ℝ)) (hH : ∀ U, 0 < H U)
    (h : ∀ (S : Finset LatticeBond) (d : LatticeBond → ℝ), (∀ e ∈ S, d e ∈ Set.Icc 0 β) →
      (∫ σ, H (pr i j σ) * bondTilt N S d σ ∂μ.toMeasure) =
        ∫ σ, H (pr i j σ) * bondTilt N S d σ ∂ν.toMeasure)
    (F : C(BondConfiguration,ℝ)) :
    (∫ σ, H (pr i j σ) * F (bondField N σ) ∂μ.toMeasure) =
      ∫ σ, H (pr i j σ) * F (bondField N σ) ∂ν.toMeasure := by
  let W (σ : SpinConfiguration N) := Real.log (H (pr i j σ))
  have he (σ) : Real.exp (W σ) = H (pr i j σ) := Real.exp_log (hH _)
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable (fun σ => Real.exp (W σ)) ρ.toMeasure := by
    simp only [he]
    exact (H.continuous.comp (continuous_pr i j)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let law (ρ : ProbabilityMeasure (SpinConfiguration N)) : ProbabilityMeasure (SpinConfiguration N) :=
    ⟨ρ.toMeasure.tilted W, isProbabilityMeasure_tilted (hi ρ)⟩
  have hZ : (∫ σ, H (pr i j σ) ∂μ.toMeasure) = ∫ σ, H (pr i j σ) ∂ν.toMeasure := by
    simpa only [bondTilt_apply, Finset.sum_empty, neg_zero, Real.exp_zero, mul_one] using
      h ∅ 0 (by simp)
  have hpos : 0 < ∫ σ, H (pr i j σ) ∂ν.toMeasure := by
    simpa only [he] using integral_exp_pos (hi ν)
  have hint (ρ : ProbabilityMeasure (SpinConfiguration N)) (G : SpinConfiguration N → ℝ) :
      (∫ σ, G σ ∂(law ρ).toMeasure) =
        (∫ σ, H (pr i j σ) * G σ ∂ρ.toMeasure) / (∫ σ, H (pr i j σ) ∂ρ.toMeasure) := by
    simp only [law, ProbabilityMeasure.coe_mk, integral_tilted, he, smul_eq_mul,
      div_mul_eq_mul_div, integral_div]
  have hb : bondLaw (law μ) = bondLaw (law ν) := by
    apply bondLaw_eq_of_tilt hβ
    intro S d hd
    rw [readings, readings, hint, hint, hZ, h S d hd]
  have hf := congrArg (fun ρ : Measure BondConfiguration => ∫ z, F z ∂ρ) hb
  dsimp only [bondLaw] at hf
  rw [integral_map (bondField N).measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (bondField N).measurable.aemeasurable F.continuous.aestronglyMeasurable,
    hint, hint, hZ] at hf
  exact (div_left_inj₀ hpos.ne').mp hf

theorem jointLaw_eq_of_tilt (hβ : 0 < β)
    (h : ∀ H : C(Record i j,ℝ), (∀ U, 0 ≤ H U) →
      ∀ (S : Finset LatticeBond) (d : LatticeBond → ℝ), (∀ e ∈ S, d e ∈ Set.Icc 0 β) →
        (∫ σ, H (pr i j σ) * bondTilt N S d σ ∂μ.toMeasure) =
          ∫ σ, H (pr i j σ) * bondTilt N S d σ ∂ν.toMeasure) :
    μ.toMeasure.map (fun σ => (pr i j σ, bondField N σ)) =
      ν.toMeasure.map (fun σ => (pr i j σ, bondField N σ)) := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro H F
  have hc : Continuous (fun p : Record i j × BondConfiguration => H p.1 * F p.2) :=
    (H.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)
  have hm := (continuous_pr i j).prodMk (bondField N).continuous
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  let G := F.toContinuousMap.comp (bondField N)
  let L (ρ : ProbabilityMeasure (SpinConfiguration N)) (K : C(Record i j,ℝ)) :=
    testIntegral ρ.toMeasure (weighted K G)
  have hl (K : C(Record i j,ℝ)) (hK : ∀ U, 0 < K U) : L μ K = L ν K :=
    weighted_bond_eq hβ K hK (h K (fun U => (hK U).le)) F.toContinuousMap
  let A := H.toContinuousMap
  let B : C(Record i j,ℝ) := ContinuousMap.const _ (‖A‖ + 1)
  have hb (U) : 0 < B U := add_pos_of_nonneg_of_pos (norm_nonneg A) one_pos
  have hab (U) : 0 < (A + B) U := by
    have hu := (abs_le.mp (show |A U| ≤ ‖A‖ by
      rw [← Real.norm_eq_abs]; exact A.norm_coe_le_norm U)).1
    change 0 < A U + (‖A‖ + 1)
    linarith
  have hsum (ρ) : L ρ (A + B) = L ρ A + L ρ B := by
    have he : weighted (A + B) G = weighted A G + weighted B G := by
      ext σ
      simp only [weighted_apply, ContinuousMap.add_apply, add_mul]
    unfold L
    rw [he, map_add]
  have he := hl (A + B) hab
  rw [hsum, hsum, hl B hb] at he
  exact add_right_cancel he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
