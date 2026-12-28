module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Single

/-! Initial estimates in the separate channels. The constants in the
thermal and magnetic estimates use only p₁ and v₁. No growing power
of the cutoff appears in the bounded channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {R M K : ℕ} {U : ℝ}

def Point (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (U : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → LatticeBond)
    (q : I → Prop) [DecidablePred q] (flag : Bool) (j : Fin 2) (i : I) σ,
    |body ν T M R K x q flag j {i} i σ| ≤ U * price ν R 1 (legs q flag {i})

theorem singleton_eq {I : Type} [Fintype I] [DecidableEq I]
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (i : I) (σ : SpinConfiguration 2) :
    cluster ν T M R K x q flag j {i} σ =
      if q i then thermal ν T M R (x i) σ else leg ν R flag j (x i) σ := by
  have he := congrFun (Induction.group_embed ν T M R K x {i}) σ
  have hi : heat (Induction.embed I i) := rfl
  rw [map_singleton,group_one,ite_eq_left hi] at he
  have hx : Induction.extend x (Induction.embed I i) = x i :=
    congrFun (Induction.extend_embed x) i
  rw [hx] at he
  rw [cluster,filter_singleton,prod_singleton]
  split_ifs
  · rw [mul_one,← he]
  · open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition in
      simp [corrected,wick,Series.mul_empty,power]

theorem point_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hU : 1 ≤ U) (hp : 2 ≤ U * Unit.p ν 1) (hv : 1 ≤ U * magnet ν 1) :
    Point ν (Unit.T ν) M R K U := by
  intro I _ _ x q _ flag j i σ
  let τ := shift (-(x i).1) σ
  change |cluster ν (Unit.T ν) M R K x q flag j {i} τ| ≤ _
  rw [singleton_eq,legs,sum_singleton]
  by_cases hq : q i
  · simp only [ite_eq_left hq,price,signal,↓reduceIte,hot,
      min_eq_left (show 1 ≤ R from hR)]
    refine (thermal_bound ν M (Unit.T_pos hν hR) (x i) τ).trans ?_
    rw [Unit.T,mul_comm 2,mul_div_mul_left _ _ (by positivity : (R:ℝ)^3 ≠ 0),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp (Unit.p_nonneg ..)
  simp only [ite_eq_right hq]
  cases flag
  · have hvol : (R:ℝ)^3 ≤ (box R).card := by
      rw [Pressure.box_card]
      exact_mod_cast Nat.pow_le_pow_left (show R ≤ 2*R+1 by omega) 3
    norm_num [price,signal]
    simp only [leg,Bool.false_eq_true,↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact (div_le_one_of_le₀ hvol (by positivity)).trans hU
    · rw [abs_zero]
      exact zero_le_one.trans hU
  · have h1 : |(τ (x i).1).val j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (τ (x i).1).val j).trans_eq (norm_eq_of_mem_sphere _)
    simp only [price,signal,↓reduceIte,one_ne_zero,spin,min_eq_left (show 1 ≤ R from hR)]
    simp only [leg,↓reduceIte]
    split_ifs
    · rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h1.trans hv) (magnet_pos hν hR).le
    · rw [abs_zero]
      exact mul_nonneg (zero_le_one.trans hU)
        (div_nonneg (magnet_pos hν zero_lt_one).le (magnet_pos hν hR).le)

theorem point (hν : IsFreeBoundaryState betaChi ν) :
    ∃ U ≥ (1 : ℝ), ∀ M R K : ℕ, 0 < R → Point ν (Unit.T ν) M R K U := by
  let U := max 1 (max (2 / Unit.p ν 1) (1 / magnet ν 1))
  have hu : 1 ≤ U := le_max_left ..
  refine ⟨U,hu,fun M R K hR => point_bound hν hR hu ?_ ?_⟩
  · exact (div_le_iff₀ (Unit.p_pos hν 1)).mp ((le_max_left ..).trans (le_max_right ..))
  · exact (div_le_iff₀ (magnet_pos hν zero_lt_one)).mp
      ((le_max_right ..).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
