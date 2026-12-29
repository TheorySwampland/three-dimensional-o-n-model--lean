module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! A finite table of complex functions admits a single linear combination
whose zero set is almost everywhere the common zero set of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Filter MeasureTheory

variable {I Ω : Type*} [Fintype I]

def combine (c : I → ℂ) (g : I → Ω → ℂ) (x : Ω) : ℂ :=
  ∑ i, c i * g i x

theorem combine_measurable {m : MeasurableSpace Ω} (c : I → ℂ) {g : I → Ω → ℂ}
    (hg : ∀ i, Measurable[m] (g i)) : Measurable[m] (combine c g) := by
  apply Finset.measurable_fun_sum
  exact fun i _ => measurable_const.mul (hg i)

private theorem ae_combine_zero (v : I → ℂ) :
    ∀ᵐ c ∂(volume : Measure (I → ℂ)), (∑ i, c i * v i) = 0 ↔ ∀ i, v i = 0 := by
  classical
  by_cases h : ∀ i, v i = 0
  · exact .of_forall fun c => iff_of_true (by simp [h]) h
  push Not at h
  obtain ⟨i,hi⟩ := h
  let T : (I → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun c => ∑ j, c j * v j
      map_add' := fun a b => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [mul_assoc,Finset.smul_sum] }
  have hs : T.ker ≠ ⊤ := by
    intro he
    have hu : Function.update (fun _ => (0 : ℂ)) i 1 ∈ T.ker := he.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hu
    change (∑ j, Function.update (fun _ => (0 : ℂ)) i 1 j * v j) = 0 at hu
    rw [Finset.sum_eq_single i] at hu
    · exact hi (by simpa using hu)
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  have hzero := Measure.addHaar_submodule (volume : Measure (I → ℂ)) T.ker hs
  have hae : ∀ᵐ c ∂(volume : Measure (I → ℂ)), c ∉ T.ker := by
    have he : {c : I → ℂ | ¬ c ∉ T.ker} = (T.ker : Set (I → ℂ)) := by
      ext c
      exact not_not
    rwa [ae_iff,he]
  exact hae.mono fun c hc => ⟨fun h => (hc h).elim,fun hall => (hi (hall i)).elim⟩

theorem exists_combine [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : I → Ω → ℂ) (hg : ∀ i, Measurable (g i)) :
    ∃ c : I → ℂ, ∀ᵐ x ∂μ, combine c g x = 0 ↔ ∀ i, g i x = 0 := by
  have hprod : Measurable fun z : Ω × (I → ℂ) => combine z.2 g z.1 := by
    apply Finset.measurable_fun_sum
    intro i _
    exact ((measurable_pi_apply i).comp measurable_snd).mul ((hg i).comp measurable_fst)
  have hm : MeasurableSet {z : Ω × (I → ℂ) | ∀ i, g i z.1 = 0} := by
    rw [Set.ofPred_forall]
    refine .iInter fun i => measurableSet_eq_fun ?_ measurable_const
    exact (hg i).comp measurable_fst
  have h := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (I → ℂ)))
    ((measurableSet_eq_fun hprod measurable_const).iff hm)).mp
      (.of_forall fun x => ae_combine_zero (fun i => g i x))
  exact h.exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
