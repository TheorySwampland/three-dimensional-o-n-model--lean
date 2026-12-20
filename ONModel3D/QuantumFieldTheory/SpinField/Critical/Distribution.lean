module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
import NonzeroQFT.OSJointConvergence
import NonzeroQFT.OSTensorPower

/-! One simultaneous extension from product tests to all joint Schwartz
tests. The same field law provides the moments of every component word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_clm_ultrafilter_limit_of_continuous_norm_bound exists_realTensor)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {μ : FieldLaw N} {F : Spacing → SpinConfiguration N → Field N}
  {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

/-- The filter refines the iterated limit of the common spatial cutoff
and the fixed mesh sequence. All word lengths and all labels use it. -/
structure JointConvergence (ν : ProbabilityMeasure (SpinConfiguration N)) (a : ℕ → Spacing)
    (M : MomentFamily N) (L : Filter (ℕ × ℕ)) : Prop where
  neBot : L.NeBot
  le : L ≤ jointFilter
  tendsto : ∀ (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n),
    Tendsto (fun p => jointSum ν (a p.1) (box p.2) l f) L (𝓝 (M n l f))

theorem exists_joint_convergence (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (a : ℕ → Spacing) :
    ∃ (M : MomentFamily N) (L : Filter (ℕ × ℕ)), JointConvergence ν a M L := by
  let u := Ultrafilter.of jointFilter
  have h (n : ℕ) (l : Fin n → Fin N) :
      ∃ A : Test 2 n →L[ℂ] ℂ, ∀ f,
        Tendsto (fun p : ℕ × ℕ => jointSum ν (a p.1) (box p.2) l f) u (𝓝 (A f)) := by
    obtain ⟨b,hb,hb0,hbound⟩ := continuous_joint_bound ht hp he n
    obtain ⟨A,hA⟩ := exists_clm_ultrafilter_limit_of_continuous_norm_bound u
      (fun p => jointSum ν (a p.1) (box p.2) l) hb hb0
      (Eventually.of_forall fun p f => hbound _ _ _ f)
    exact ⟨A, fun f => (hA f).1⟩
  choose M hM using h
  exact ⟨M, u, inferInstance, Ultrafilter.of_le _, hM⟩

theorem JointConvergence.represents (h : JointConvergence ν a M L)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    RepresentsMoments μ M := by
  have := h.neBot
  intro n l f
  obtain ⟨t,he⟩ := exists_realTensor n f
  exact ⟨(hl.2 n _).1, t, he, tendsto_nhds_unique (h.tendsto n l t)
    ((tendsto_jointSum_tensor hF hl l f t he).mono_left h.le)⟩

/-- OS II growth with explicit s = 4 and γ = 2 on full tests. -/
theorem JointConvergence.full_growth (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    ‖M n l f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * growthSeminorm (n*4) f := by
  have := h.neBot
  exact le_of_tendsto (h.tendsto n l f).norm
    (Eventually.of_forall fun _ => norm_jointSum_le ht hp he _ _ l f)

/-- The exact growth clause of the joint OS definition. -/
theorem JointConvergence.growth (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) :
    ∃ (s : ℕ) (A γ : ℝ), 0 < s ∧ 0 < A ∧
      ∀ n : ℕ, 0 < n → ∀ (l : Fin n → Fin N) (f : QFTInfra.OsterwalderSchraderAxiom.ZeroTest 2 n),
        ‖M n l f.val‖ ≤ A * (n.factorial : ℝ)^γ * growthSeminorm (n*s) f.val := by
  refine ⟨4,growthConstant,2,by norm_num,growthConstant_pos,fun n _ l f => ?_⟩
  rw [Real.rpow_two]
  exact h.full_growth ht hp he n l f.val

theorem RepresentsMoments.normalized (hm : RepresentsMoments μ M)
    (l : Fin 0 → Fin N) (f : Test 2 0) : M 0 l f = f 0 := by
  obtain ⟨_,t,ht,h⟩ := hm 0 l Fin.elim0
  have ht1 (x) : t x = 1 := by simpa using ht x
  have h1 : M 0 l t = 1 := by simpa [mixedMoment] using h
  have hf : f = f 0 • t := by
    ext x
    simp [ht1, Subsingleton.elim x (0 : Config 2 0)]
  exact (congrArg (M 0 l) hf).trans (by simp [h1])

/-- The extension agrees with any specified product test, regardless of
which witness was used in the definition of the moment family. -/
theorem RepresentsMoments.tensor (hm : RepresentsMoments μ M) {n : ℕ} (l : Fin n → Fin N)
    (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ j, f j (x j) : ℝ)) :
    M n l t = (mixedMoment μ (fun j => componentTest (l j) (f j)) : ℂ) := by
  obtain ⟨_,u,hu,h⟩ := hm n l f
  exact (congrArg (M n l) (SchwartzMap.ext fun x => (he x).trans (hu x).symm)).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
