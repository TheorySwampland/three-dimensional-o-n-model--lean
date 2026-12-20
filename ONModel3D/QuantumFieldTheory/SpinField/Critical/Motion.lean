module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Infinite
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic

/-! The common filter admits simultaneous changes of the test and of the
lattice coordinates. The cutoff is removed at each fixed mesh before
a lattice change of variables is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

theorem jointFilter_fst : Tendsto Prod.fst jointFilter atTop := by
  intro S hS
  change ∀ᶠ p in jointFilter, p.1 ∈ S
  rw [jointFilter, eventually_curry_iff]
  filter_upwards [hS] with j hj
  exact Eventually.of_forall fun _ => hj

/-- Pass from centered finite sums to the full lattice in the inner limit,
even for a test that depends on the outer mesh. -/
theorem tendsto_joint_tail (ν : ProbabilityMeasure (SpinConfiguration N)) (a : ℕ → Spacing)
    (l : Fin n → Fin N) (v : ℕ → Test 2 n) :
    Tendsto (fun p => jointSum ν (a p.1) (box p.2) l (v p.1) -
      ∑' z, jointTerm ν (a p.1) l (v p.1) z) jointFilter (𝓝 0) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
  rw [jointFilter, eventually_curry_iff]
  refine Eventually.of_forall fun j => ?_
  have h := (tendsto_jointSum_tsum ν (a j) l (v j)).sub (tendsto_const_nhds
    (x := ∑' z, jointTerm ν (a j) l (v j) z))
  rw [sub_self] at h
  exact h hU

theorem JointConvergence.tsum (h : JointConvergence ν a M L)
    (l : Fin n → Fin N) (f : Test 2 n) :
    Tendsto (fun p => ∑' z, jointTerm ν (a p.1) l f z) L (𝓝 (M n l f)) := by
  simpa only [sub_zero, sub_sub_cancel] using
    (h.tendsto n l f).sub ((tendsto_joint_tail ν a l (fun _ => f)).mono_left h.le)

theorem JointConvergence.moving (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (l : Fin n → Fin N) {v : ℕ → Test 2 n} {g : Test 2 n} (hv : Tendsto v atTop (𝓝 g)) :
    Tendsto (fun p => ∑' z, jointTerm ν (a p.1) l (v p.1) z) L (𝓝 (M n l g)) := by
  obtain ⟨b,hb,hb0,hbound⟩ := continuous_joint_bound ht hp he n
  have hd : Tendsto (fun p : ℕ × ℕ => v p.1 - g) L (𝓝 0) := by
    simpa using (hv.comp (jointFilter_fst.mono_left h.le)).sub
      (tendsto_const_nhds (x := g))
  have hz : Tendsto (fun p => jointSum ν (a p.1) (box p.2) l (v p.1 - g)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => hbound _ _ l (v p.1 - g)) ?_
    simpa only [hb0, Function.comp_def] using (hb.tendsto 0).comp hd
  simp only [map_sub] at hz
  have hj := hz.add (h.tendsto n l g)
  simp only [zero_add, sub_add_cancel] at hj
  simpa only [sub_zero, sub_sub_cancel] using
    hj.sub ((tendsto_joint_tail ν a l v).mono_left h.le)

/-- Exact lattice symmetries pass to full joint tests. -/
theorem JointConvergence.reindex (h : JointConvergence ν a M L) (l : Fin n → Fin N)
    (e : Site ≃ Site)
    (he : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e) ν.toMeasure ν.toMeasure)
    (f g : Test 2 n) (hfg : ∀ b z, g (jointPoint b z) = f (jointPoint b (e ∘ z))) :
    M n l g = M n l f := by
  have := h.neBot
  exact tendsto_nhds_unique_of_eventuallyEq (h.tsum l g) (h.tsum l f)
    (Eventually.of_forall fun _ => tsum_jointTerm_reindex _ l e he f g (hfg _))

theorem JointConvergence.cubic (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν)
    (l : Fin n → Fin N) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun j i => (ε i : ℝ) * x j (π i))) :
    M n l g = M n l f := by
  let e : Site ≃ Site := {
    toFun := signedPermutation π ε
    invFun := fun x i => ε (π.symm i) * x (π.symm i)
    left_inv := by
      intro x
      funext i
      rcases hε (π.symm i) with hi | hi <;> simp [signedPermutation, hi]
    right_inv := by
      intro x
      funext i
      rcases hε i with hi | hi <;> simp [signedPermutation, hi] }
  apply h.reindex l e (hc π ε hε)
  intro b z
  rw [hfg]
  apply congrArg f
  funext j i
  simp only [jointPoint, latticePoint, Function.comp_apply, e, Equiv.coe_fn_mk,
    signedPermutation, Int.cast_mul]
  ring

theorem JointConvergence.inversion (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν)
    (l : Fin n → Fin N) (f g : Test 2 n) (hfg : ∀ x, g x = f (-x)) :
    M n l g = M n l f := by
  apply h.cubic hc l (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl)
  intro x
  rw [hfg]
  apply congrArg f
  funext j i
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
