module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cube

/-! Compare the actual conditional means of two positive insertions
on a coordinate plane. The mismatched pairing bounds the probability
that the wrong insertion wins, including ties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics
open CenterPlane (observed observed_le measurable_observed)
open Stiffness.Markov (lower upper level level_subset_upper)
open NonGaussian.Threshold (betaChi_pos)

variable {A : Set Site} {i : Fin 3} {c : ℤ} {p q : Pair}

private theorem predicted (A : Set Site) (p : Pair) :
    vacuum[⇑p.X | observed 2 A] =ᵐ[vacuum] predictOld A p.X :=
  ProbabilityTheory.condExp_ae_eq_integral_condExpKernel (observed_le _ _) (Wall.integrable p.X)

private theorem predicted_nonneg (A : Set Site) (p : Pair) (σ : Spin) :
    0 ≤ predictOld A p.X σ := integral_nonneg p.near_nonneg

def rank (A : Set Site) (p : Pair) : Reading :=
  fun σ => predictOld A p.X σ / (1 + predictOld A p.X σ)

theorem rank_on (A : Set Site) (p : Pair) : DependsOn (rank A p) A := by
  intro σ τ he
  unfold rank
  rw [predictOld_on A _ he]

theorem rank_valid (A : Set Site) (p : Pair) : Valid (rank A p) := by
  have hm : Measurable (predictOld A p.X) :=
    p.X.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
  refine ⟨hm.div (measurable_const.add hm),fun σ => ?_⟩
  have hp := predicted_nonneg A p σ
  have h₁ := add_pos_of_pos_of_nonneg zero_lt_one hp
  exact ⟨div_nonneg hp h₁.le,(div_le_one h₁).mpr (le_add_of_nonneg_left zero_le_one)⟩

private theorem rank_le {σ : Spin} (h : rank A p σ ≤ rank A q σ) :
    predictOld A p.X σ ≤ predictOld A q.X σ := by
  have h₁ := add_pos_of_pos_of_nonneg zero_lt_one (predicted_nonneg A p σ)
  have h₂ := add_pos_of_pos_of_nonneg zero_lt_one (predicted_nonneg A q σ)
  have he := (div_le_div_iff₀ h₁ h₂).mp h
  linarith only [he]

private theorem pull_plane (hp : DependsOn p.X (upper i c))
    {Y : Reading} (hm : Measurable Y) (hd : DependsOn Y (lower i c))
    (hi : Integrable Y vacuum) :
    (∫ σ, p.X σ * Y σ ∂vacuum) = ∫ σ, predictOld (level i c) p.X σ * Y σ ∂vacuum := by
  have hX : Integrable (⇑p.X * Y) vacuum :=
    hi.bdd_mul p.X.continuous.aestronglyMeasurable (.of_forall p.X.norm_coe_le_norm)
  rw [Stiffness.Markov.integral_mul_condExp (Wall.integrable p.X)
    (measurable_observed hm hd).stronglyMeasurable hX]
  have hh := Stiffness.Markov.given_lower betaChi_pos Detection.Positive.Transfer.phase i c
    (Wall.integrable p.X) (measurable_observed p.X.continuous.measurable hp).stronglyMeasurable
  exact integral_congr_ae ((hh.trans (predicted _ p)).mono fun _ h => congrArg (· * _) h)

theorem duel_plane (hp : DependsOn p.X (upper i c)) (hq : DependsOn q.X (upper i c))
    (hy : DependsOn p.Y (lower i c)) :
    (fieldMeasure p).toMeasure.real {σ | rank (level i c) p σ ≤ rank (level i c) q σ} ≤
      ∫ σ, q.X σ * p.Y σ ∂vacuum := by
  let E := {σ | rank (level i c) p σ ≤ rank (level i c) q σ}
  have he : Reads (lower i c) E := by
    have hu : level i c ⊆ lower i c := fun _ h => le_of_eq h
    refine ⟨measurableSet_le (rank_valid _ _).1 (rank_valid _ _).1,fun σ τ h => ?_⟩
    simp only [E,Set.mem_ofPred_eq,(rank_on _ p).mono hu h,(rank_on _ q).mono hu h]
  have ha : (fieldMeasure p).toMeasure.real E = ∫ σ, p.X σ * E.indicator p.Y σ ∂vacuum := by
    rw [← integral_indicator_one he.1]
    change (∫ σ, E.indicator (fun _ => (1:ℝ)) σ
      ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
    rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [ENNReal.toReal_ofReal (p.source_nonneg σ),smul_eq_mul]
    by_cases h : σ ∈ E <;> simp [h,Pair.source]
  rw [ha,pull_plane hp (p.Y.continuous.measurable.indicator he.1) (he.indicator hy)
    ((Wall.integrable _).indicator he.1),pull_plane hq p.Y.continuous.measurable hy
      (Wall.integrable _)]
  have hi (r : Pair) : Integrable (predictOld (level i c) r.X) vacuum :=
    integrable_condExp.congr (predicted _ r)
  have hu : Integrable (fun σ => predictOld (level i c) p.X σ * E.indicator p.Y σ) vacuum :=
    (hi p).mul_bdd (p.Y.continuous.measurable.indicator he.1).aestronglyMeasurable
      (.of_forall fun σ => by
        by_cases h : σ ∈ E
        · rw [Set.indicator_of_mem h]; exact p.Y.norm_coe_le_norm σ
        rw [Set.indicator_of_notMem h,norm_zero]; exact norm_nonneg _)
  refine integral_mono hu (Stiffness.Markov.integrable_mul (hi q) p.Y) fun σ => ?_
  by_cases h : σ ∈ E
  · rw [Set.indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right (rank_le h) (p.far_nonneg σ)
  rw [Set.indicator_of_notMem h,mul_zero]
  exact mul_nonneg (predicted_nonneg _ _ _) (p.far_nonneg σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
