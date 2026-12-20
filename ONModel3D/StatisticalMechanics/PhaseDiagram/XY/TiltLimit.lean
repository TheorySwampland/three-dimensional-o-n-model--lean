module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Interior

/-! Conditional averaging is done at the original coupling. Exhausting the
lattice then controls local Laplace transforms of any Gibbs law by its
individual bond gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {Λ : Finset Site} {S : Finset LatticeBond} {β : ℝ} {d : LatticeBond → ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem tilt_bound_volume (hβ : 0 ≤ β) (hS : S ⊆ incidentBonds Λ)
    (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β) (hg : IsGibbsState β μ) :
    |readings μ (bondTilt 2 S d) - readings (plusLaw β Λ) (bondTilt 2 S d)| ≤
      Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, d e *
        (readings (plusLaw β Λ) (bondValue 2 e) - readings μ (bondValue 2 e)) := by
  let T := bondTilt 2 S d
  let Q (e : LatticeBond) (σ : SpinConfiguration 2) := d e *
    (readings (plusLaw β Λ) (bondValue 2 e) - readings (updateLaw β Λ σ) (bondValue 2 e))
  have hi (e) : Integrable (Q e) μ.toMeasure :=
    ((integrable_const _).sub (integrable_update_reading β Λ (bondValue 2 e) μ)).const_mul _
  have he (e) : (∫ σ, Q e σ ∂μ.toMeasure) = d e *
      (readings (plusLaw β Λ) (bondValue 2 e) - readings μ (bondValue 2 e)) := by
    unfold Q
    rw [integral_const_mul,integral_sub (integrable_const _) (integrable_update_reading _ _ _ _),
      integral_const,probReal_univ,one_smul,← gibbs_reading hg]
  have hl : readings μ T - readings (plusLaw β Λ) T =
      ∫ σ, readings (updateLaw β Λ σ) T - readings (plusLaw β Λ) T ∂μ.toMeasure := by
    rw [integral_sub (integrable_update_reading _ _ _ _) (integrable_const _),
      integral_const,probReal_univ,one_smul,← gibbs_reading hg]
  rw [hl]
  refine abs_integral_le_integral_abs.trans ?_
  have hr : Integrable (fun σ => Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, Q e σ) μ.toMeasure :=
    (integrable_finsetSum _ (fun e _ => hi e)).const_mul _
  refine (integral_mono ((integrable_update_reading β Λ T μ).sub
    (integrable_const (readings (plusLaw β Λ) T))).abs hr (update_tilt_bound hβ hS hd)).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun e _ => hi e)]
  simp only [he]

theorem eventually_incident (S : Finset LatticeBond) :
    ∀ᶠ r in atTop, S ⊆ incidentBonds (box r) := by
  filter_upwards [eventually_subset_box (S.image Prod.fst)] with r hr e he
  exact mem_incident.mpr (.inl (hr (Finset.mem_image_of_mem _ he)))

theorem tilt_bound (hβ : 0 ≤ β) (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β)
    (hg : IsGibbsState β μ) :
    |readings μ (bondTilt 2 S d) - readings (plusState β) (bondTilt 2 S d)| ≤
      Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, d e *
        (readings (plusState β) (bondValue 2 e) - readings μ (bondValue 2 e)) := by
  let P (ν : ProbabilityMeasure (SpinConfiguration 2)) :=
    |readings μ (bondTilt 2 S d) - readings ν (bondTilt 2 S d)|
  let Q (ν : ProbabilityMeasure (SpinConfiguration 2)) :=
    Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, d e *
      (readings ν (bondValue 2 e) - readings μ (bondValue 2 e))
  have hp : Continuous P := (continuous_const.sub (continuous_readings_test _)).abs
  have hq : Continuous Q :=
    continuous_const.mul (continuous_finsetSum _ fun e _ =>
      continuous_const.mul ((continuous_readings_test _).sub continuous_const))
  exact (isClosed_le hp hq).mem_of_tendsto (tendsto_plusLaw hβ eventually_subset_box)
    ((eventually_incident S).mono fun _ hr => tilt_bound_volume hβ hr hd hg)

theorem tilt_eq_of_bond_eq (hβ : 0 ≤ β) (hg : IsGibbsState β μ)
    (he : ∀ e ∈ S, readings μ (bondValue 2 e) = readings (plusState β) (bondValue 2 e))
    (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β) :
    readings μ (bondTilt 2 S d) = readings (plusState β) (bondTilt 2 S d) := by
  have h := tilt_bound hβ hd hg
  rw [Finset.sum_eq_zero (s := S) (f := fun e => d e *
      (readings (plusState β) (bondValue 2 e) - readings μ (bondValue 2 e)))
      (fun e he' => by rw [he e he',sub_self,mul_zero]),mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
