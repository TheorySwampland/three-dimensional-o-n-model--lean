module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Surface

/-! A stationary law within a surface cost of a Gibbs state in the
field satisfies the same Gibbs equations. The comparison state need not be
stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (window SurfaceBound)
open XY.Current (Packing packing)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {S : Finset Site}
  {κ μ : ProbabilityMeasure (SpinConfiguration N)}

theorem residual_mean_le (hs : SurfaceBound κ μ) (ht : IsTranslationInvariant κ)
    (hμ : IsFieldGibbs β e h μ) (Λ : Finset Site) (F : C(Pattern N S,ℝ)) (c : ℝ) :
    c * (∫ σ, residual β e h Λ F σ ∂κ.toMeasure) ≤ 0 := by
  let Z := residual β e h Λ F
  let b := |c| * ‖Z‖
  let D (σ : SpinConfiguration N) := b + c * Z σ
  have hc : Continuous D := continuous_const.add (continuous_const.mul Z.continuous)
  have hp (σ) : 0 ≤ D σ := by
    have h : |c * Z σ| ≤ b := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using Z.norm_coe_le_norm σ) (abs_nonneg c)
    exact neg_le_iff_add_nonneg'.mp (neg_le.mp ((neg_le_abs _).trans h))
  have hd : DependsOn D (window Λ S : Set Site) :=
    fun _ _ he => congrArg (fun z => b + c * z) (residual_depends β e h Λ F he)
  let P := packing (window Λ S)
  have hh := hs.integral_le ht hc hp hd P (show 0 ≤ b by unfold b; positivity)
    (fun n J => (packed_product hμ Λ F P n b c J).le)
  unfold D at hh
  rw [integral_add (integrable_const _) ((integrable_test κ Z).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at hh
  change c * (∫ σ, Z σ ∂κ.toMeasure) ≤ 0
  linarith only [hh]

/-- Stationary replacement at a surface cost keeps the field specification. -/
theorem fieldGibbs_of_surface (hs : SurfaceBound κ μ) (ht : IsTranslationInvariant κ)
    (hμ : IsFieldGibbs β e h μ) : IsFieldGibbs β e h κ := by
  rw [fieldGibbs_iff]
  intro Λ S F
  have hz : (∫ σ, residual β e h Λ F σ ∂κ.toMeasure) = 0 := by
    linarith only [residual_mean_le hs ht hμ Λ F 1,residual_mean_le hs ht hμ Λ F (-1)]
  change (∫ σ, observe F σ - fieldResample β e h Λ (observe F) σ ∂κ.toMeasure) = 0 at hz
  rw [integral_sub (integrable_test κ _) ((continuous_fieldResample β e h Λ
    (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))] at hz
  exact sub_eq_zero.mp hz

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
