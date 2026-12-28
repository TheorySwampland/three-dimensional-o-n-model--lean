module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan

/-! The first displacement moment of a plan is controlled by its
total absolute size and one power of the support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


open Displacement

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {H ρ : ℝ} {X : Ξ → Site → Observable}

omit [MeasurableSpace Ξ] in
theorem norm_first (r : ℕ) (X : Ξ → Site → Observable) (j : Fin 3)
    (p : Ξ × SpinConfiguration 2) :
    ‖first r (X p.1) j p.2‖ ≤ (r : ℝ) * mass r X p := by
  simp only [first, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mass, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hl := abs_le.mpr (Displacement.coord_le hu j)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (abs_nonneg _)

omit [IsProbabilityMeasure π] in
theorem PlanBound.measurable_first (h : PlanBound π ν r X H) (j : Fin 3) :
    Measurable (fun p : Ξ × SpinConfiguration 2 => first r (X p.1) j p.2) := by
  simp only [first, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun u hu => (h.measurable u hu).const_mul _

theorem PlanBound.first_estimate (h : PlanBound π ν r X H) (hρ : 0 ≤ ρ) (j : Fin 3) :
    MemLp (first r (restore π ρ X) j) 6 (freeCube (2*r)).toMeasure ∧
      lpNorm (first r (restore π ρ X) j) 6 (freeCube (2*r)).toMeasure ≤ ρ * H * r := by
  have hl := h.sixth.const_smul (r : ℝ)
  have hm := h.measurable_first j
  have hL := hl.mono' hm.aestronglyMeasurable (.of_forall (norm_first r X j))
  obtain ⟨h₁,h₂⟩ := mean_sixth (F := fun ξ => first r (X ξ) j) hm hL
  rw [first_restore ρ h.finite]
  refine ⟨h₁.const_smul ρ, ?_⟩
  have ht := h₂.trans (lpNorm_mono_real hl (norm_first r X j))
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at ht
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl, Real.norm_eq_abs, abs_of_nonneg hρ, mul_assoc,
    mul_comm H]
  exact mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left h.sixth_le (Nat.cast_nonneg _))) hρ

theorem PlanBound.restore_bound (h : PlanBound π ν r X H) (hρ : 0 ≤ ρ)
    (hinv : PlanBound.Invariant π r X) :
    ArrayBound ν r (restore π ρ X) (ρ * H) := by
  refine ⟨mul_nonneg hρ h.nonneg,fun _ hu => h.inBox ρ hu,?_,fun _ hu => h.mean_zero ρ hu,
    fun _ hu => h.flip ρ hu,fun _ hu => h.integrable_restore ρ hu,h.mass_restore hρ,
    fun i => (h.first_estimate hρ i).1,fun i => (h.first_estimate hρ i).2⟩
  intro u hu O σ τ he
  exact congrArg (fun t : ℝ => ρ • t)
    (integral_congr_ae ((hinv u hu).mono fun _ hξ => hξ O σ τ he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
