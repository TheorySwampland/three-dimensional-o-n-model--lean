module

public import ONModel3D.StatisticalMechanics.LayerChain.Density
public import ONModel3D.StatisticalMechanics.LayerChain.Neighbor

/-! The probability law obtained by a finite number of row updates in
center-plane/short.md, lines 9–14. Its one-row and two-row readings coincide
exactly with those of the stationary Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Stack

variable {N : ℕ+} (D : Stack N)

theorem integral_terminal (n : ℕ) (F : C(D.Row,ℝ)) :
    (∫ σ, F (D.row n σ) * D.density n σ ∂D.ρ.toMeasure) =
      ∫ σ, F (D.row n σ) ∂D.μ.toMeasure := by
  induction n generalizing F with
  | zero =>
    let H : C(SpinConfiguration N,ℝ) :=
      ⟨fun σ => F (D.row 0 σ) * D.density 0 σ,
        (F.continuous.comp (D.continuous_row 0)).mul (D.density 0).continuous⟩
    refine (D.integral_replace 0 H).trans ?_
    rw [integral_row]
    simp only [H,ContinuousMap.coe_mk,density_zero,row_replace_self,
      integral_const,probReal_univ,one_smul]
  | succ n ih =>
    refine Eq.trans ?_ ((ih (D.after F)).trans ?_)
    · simpa only [ContinuousMap.one_apply,one_mul,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,after] using
        D.integrate_last n 1 (fun _ _ => rfl) (F.comp ⟨Prod.snd,continuous_snd⟩)
    · simpa only [ContinuousMap.one_apply,mul_one] using (D.integral_after n F 1).symm

theorem integral_density (n : ℕ) : (∫ σ, D.density n σ ∂D.ρ.toMeasure) = 1 := by
  simpa using D.integral_terminal n 1

def law (n : ℕ) : ProbabilityMeasure (SpinConfiguration N) :=
  ⟨D.ρ.toMeasure.withDensity (fun σ => ENNReal.ofReal (D.density n σ)), by
    constructor
    have hi : Integrable (D.density n) D.ρ.toMeasure :=
      (D.density n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hp : 0 ≤ᵐ[D.ρ.toMeasure] (D.density n) :=
      Eventually.of_forall fun σ => (D.density_pos n σ).le
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hp,integral_density,ENNReal.ofReal_one]⟩

theorem integral_law (n : ℕ) (F : SpinConfiguration N → ℝ) :
    (∫ σ, F σ ∂(D.law n).toMeasure) = ∫ σ, F σ * D.density n σ ∂D.ρ.toMeasure := by
  change (∫ σ, F σ ∂D.ρ.toMeasure.withDensity (fun σ => ENNReal.ofReal (D.density n σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      (D.density n).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with σ
  rw [ENNReal.toReal_ofReal (D.density_pos n σ).le,smul_eq_mul,mul_comm]

theorem law_prefix {m n : ℕ} (hmn : m ≤ n) (F : C(SpinConfiguration N,ℝ))
    (hF : ∀ i, m < i → ∀ σ x, F (D.replace i σ x) = F σ) :
    (∫ σ, F σ ∂(D.law n).toMeasure) =
      ∫ σ, F σ * D.density m σ ∂D.ρ.toMeasure := by
  rw [integral_law]
  exact D.discard_tail hmn F hF

theorem law_row {i n : ℕ} (hi : i ≤ n) (F : C(D.Row,ℝ)) :
    (∫ σ, F (D.row i σ) ∂(D.law n).toMeasure) = ∫ σ, F (D.row i σ) ∂D.μ.toMeasure := by
  let H : C(SpinConfiguration N,ℝ) := ⟨_,F.continuous.comp (D.continuous_row i)⟩
  exact (D.law_prefix hi H fun _ hj σ x => congrArg F
    (D.row_replace (Nat.ne_of_lt hj) σ x)).trans (D.integral_terminal i F)

theorem law_pair {i n : ℕ} (hi : i < n) (H : C(D.Row × D.Row,ℝ)) :
    (∫ σ, H (D.row i σ,D.row (i+1) σ) ∂(D.law n).toMeasure) =
      ∫ σ, H (D.row i σ,D.row (i+1) σ) ∂D.μ.toMeasure := by
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨_,H.continuous.comp ((D.continuous_row i).prodMk (D.continuous_row (i+1)))⟩
  refine (D.law_prefix (Nat.succ_le_of_lt hi) G ?_).trans ?_
  · intro j hj σ x
    exact congrArg H (Prod.ext (D.row_replace (by omega : i ≠ j) σ x)
      (D.row_replace (Nat.ne_of_lt hj) σ x))
  refine Eq.trans ?_ ((D.integral_terminal i (D.advance H)).trans ?_)
  · simpa only [G,ContinuousMap.coe_mk,Function.comp_apply,ContinuousMap.one_apply,one_mul,
      Nat.succ_eq_add_one] using
      D.integrate_last i 1 (fun _ _ => rfl) H
  · rw [integral_row,integral_rows]
    simp only [advance_mul]

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
