module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Select

/-!
# Physical shell estimates on a slowly shrinking schedule

The same schedule serves every fixed positive observation distance and
every symmetric matrix in the entrywise unit ball. The bound retains
the exact inverse third power of the physical distance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor


variable {a : ℕ → Spacing} {R : ℕ → ℕ+} {p : ℕ → ℕ} {C ρ : ℝ}

theorem physical_continuous (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing)
    (r : ℕ+) (A : Tensor) : Continuous (physical Δ B z b r A) := by
  have h : Continuous ((-(b.val⁻¹)^3) • template Δ B z r A) :=
    (template_continuous Δ B z r A).const_smul (-(b.val⁻¹)^3)
  rw [physical_eq] at h
  simpa only [inv_smul_smul₀ (ratio_pos Δ z b r).ne'] using h.const_smul (ratio Δ z b r)⁻¹

theorem physical_local (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing)
    (r : ℕ+) (A : Tensor) : DependsOn (physical Δ B z b r A) (box r.val : Set Site) := by
  intro σ τ h
  have he := template_dependsOn Δ B z r A h
  have heq : ((-(b.val⁻¹)^3) • template Δ B z r A) σ =
      ((-(b.val⁻¹)^3) • template Δ B z r A) τ := by simp only [Pi.smul_apply, he]
  rw [physical_eq] at heq
  exact mul_left_cancel₀ (ratio_pos Δ z b r).ne' heq

theorem Schedule.moving (h : Schedule Δ B z a R C) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * p k) atTop (𝓝 ρ)) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ A : Tensor, UnitTest A →
      prediction (physical Δ B z (a k) (R k) A) (p k) ≤ C / ρ^3 + ε := by
  have hu := (h.small.const_mul 16)
  rw [mul_zero] at hu
  have hv : Tendsto (fun k => C / ((a k).val * p k)^3) atTop (𝓝 (C / ρ^3)) :=
    tendsto_const_nhds.div (hp.pow 3) (pow_pos hρ _).ne'
  filter_upwards [h.bound (ρ+1), hu.eventually_le_const (half_pos hρ),
    hp.eventually_const_le (half_lt_self hρ), hp.eventually_le_const (lt_add_one ρ),
    hv.eventually_le_const (lt_add_of_pos_right _ hε)] with k hk hl hm hr ht A ha
  have hle : 16 * (R k).val ≤ p k := by
    have h' : (16 : ℝ) * (R k).val ≤ p k := by
      apply le_of_mul_le_mul_left _ (a k).property
      rw [mul_left_comm]
      exact hl.trans hm
    exact_mod_cast h'
  refine le_trans ?_ ht
  exact (le_div_iff₀' (pow_pos ((half_pos hρ).trans_le hm) 3)).mpr (hk _ hle hr A ha)

theorem Schedule.at_radius (h : Schedule Δ B z a R C) (ha : Vanishing a)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ A : Tensor, UnitTest A →
      prediction (physical Δ B z (a k) (R k) A) ⌊ρ / (a k).val⌋₊ ≤ C / ρ^3 + ε := by
  simp only [div_eq_mul_inv ρ]
  exact h.moving hρ (floor_radius ha hρ).2 hε

theorem Schedule.limsup_le (h : Schedule Δ B z a R C) (ha : Vanishing a)
    (hρ : 0 < ρ) {A : ℕ → Tensor} (hA : ∀ k, UnitTest (A k)) :
    limsup (fun k => prediction (physical Δ B z (a k) (R k) (A k)) ⌊ρ / (a k).val⌋₊)
      atTop ≤ C / ρ^3 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (fun _ => prediction_nonneg _ _)
  · exact (h.at_radius ha hρ hε).mono fun k hk => hk _ (hA k)

end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
