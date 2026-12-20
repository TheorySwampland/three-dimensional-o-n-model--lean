module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tensor
import NonzeroQFT.OSJointConvergence

/-! The tensor moments determine the joint distributions uniquely. Hence
the auxiliary ultrafilter disappears on any mesh admitting a field limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (eq_of_eqOn_realTensors exists_clm_ultrafilter_limit_of_continuous_norm_bound)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M S : MomentFamily N} {μ : FieldLaw N}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

theorem RepresentsMoments.unique (hM : RepresentsMoments μ M) (hS : RepresentsMoments μ S) :
    M = S := by
  funext n l
  apply eq_of_eqOn_realTensors jointTensorDensity
  intro f g h
  exact (hM.tensor l f g h).trans (hS.tensor l f g h).symm

/-- For each ultrafilter refining the same iterated limit, the continuous
extension agrees with all product moments, hence with the prescribed
distribution on every test. No extra subsequence is selected. -/
theorem RepresentsMoments.convergence (hm : RepresentsMoments μ M)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    JointConvergence ν a M jointFilter := by
  refine ⟨inferInstance, le_rfl, fun n l f => (tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro u hu
  obtain ⟨b,hb,hb0,hbound⟩ := continuous_joint_bound ht hp he n
  obtain ⟨A,hA⟩ := exists_clm_ultrafilter_limit_of_continuous_norm_bound u
    (fun p => jointSum ν (a p.1) (box p.2) l) hb hb0
    (Eventually.of_forall fun p t => hbound _ _ _ t)
  have heq : A = M n l := by
    apply eq_of_eqOn_realTensors jointTensorDensity
    intro g t h
    rw [hm.tensor l g t h]
    exact tendsto_nhds_unique (hA t).1 ((tendsto_jointSum_tensor hF hl l g t h).mono_left hu)
  rw [← heq]
  exact (hA f).1

theorem exists_joint_limit (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    ∃ M, RepresentsMoments μ M ∧ JointConvergence ν a M jointFilter := by
  obtain ⟨M,L,h⟩ := exists_joint_convergence ht hp he a
  have hm := h.represents hF hl
  exact ⟨M, hm, hm.convergence ht hp he hF hl⟩

/-- After summing the whole lattice, the same ordinary sequence of spacings
gives pointwise convergence for every order, component word and test. -/
theorem JointConvergence.full_lattice (h : JointConvergence ν a M jointFilter)
    (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    Tendsto (fun j => ∑' z, jointTerm ν (a j) l f z) atTop (𝓝 (M n l f)) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
  have he : ∀ᶠ p in jointFilter, (∑' z, jointTerm ν (a p.1) l f z) ∈ U := h.tsum l f hU
  rw [jointFilter, eventually_curry_iff] at he
  filter_upwards [he] with j hj
  exact hj.exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
