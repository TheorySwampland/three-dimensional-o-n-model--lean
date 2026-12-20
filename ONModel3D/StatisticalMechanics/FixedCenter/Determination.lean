module

public import ONModel3D.StatisticalMechanics.FixedCenter.Test
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Recovery from two-block moments in center-plane/twoblock.md, lines 34–41.
The words form a self-adjoint multiplicative family. Single letters recover
both coordinate pairs, so its complex span is dense on the configuration space. -/

noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial (Split)
open scoped ComplexConjugate Pointwise

variable {V : Type} {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N}

private theorem append_word (p q : Letters V) (z : V → ℝ × ℝ) :
    word (p ++ q) z = word p z * word q z := by
  induction p with
  | nil => simp [word]
  | cons ib p ih =>
    obtain ⟨a, b⟩ := ib
    rw [List.cons_append, word, word, ih, mul_assoc]

private theorem conjugate_word (p : Letters V) (z : V → ℝ × ℝ) :
    word (p.map fun e => (e.1, !e.2)) z = conj (word p z) := by
  induction p with
  | nil => simp [word]
  | cons ib p ih =>
    obtain ⟨a, b⟩ := ib
    have he : letter (!b) (z a) = conj (letter b (z a)) := by
      cases b <;> simp [letter]
    rw [List.map_cons, word, word, he, ih, map_mul]

private theorem letter_injective : Function.Injective (letter false) := by
  intro u v he
  exact Prod.ext (by simpa [letter] using congrArg Complex.re he)
    (by simpa [letter] using congrArg Complex.im he)

variable (D : Split A i j)

private def jointMap (p q : Letters Site) : C(SpinConfiguration N, ℂ) :=
  ⟨joint D p q, continuous_joint D p q⟩

private def jointMonoid : Submonoid C(SpinConfiguration N, ℂ) where
  carrier := {f | ∃ p q, f = jointMap D p q}
  one_mem' := by
    refine ⟨[], [], ContinuousMap.ext fun σ => ?_⟩
    simp [jointMap, joint, first, second, word]
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨r, s, rfl⟩
    refine ⟨p ++ r, q ++ s, ContinuousMap.ext fun σ => ?_⟩
    simp only [ContinuousMap.mul_apply, jointMap, ContinuousMap.coe_mk, joint, first, second,
      append_word]
    ac_rfl

private theorem joint_star :
    star (jointMonoid D : Set C(SpinConfiguration N, ℂ)) ⊆ jointMonoid D := by
  apply Set.star_subset.mpr
  rintro _ ⟨p, q, rfl⟩
  refine ⟨p.map fun e => (e.1, !e.2), q.map fun e => (e.1, !e.2),
    ContinuousMap.ext fun σ => ?_⟩
  change conj (joint D p q σ) = joint D _ _ σ
  simp only [joint, first, second, conjugate_word, map_mul]

private theorem joint_separates (σ τ : SpinConfiguration N) (hne : σ ≠ τ) :
    ∃ p q : Letters Site, joint D p q σ ≠ joint D p q τ := by
  by_contra! h
  apply hne
  funext a
  apply coord_injective D
  apply Prod.ext
  · apply letter_injective
    simpa only [joint, first, second, word, mul_one] using h [(a, false)] []
  · apply letter_injective
    simpa only [joint, first, second, word, mul_one, one_mul] using h [] [(a, false)]

private theorem dense_joint :
    Dense (Submodule.span ℂ (jointMonoid D : Set C(SpinConfiguration N, ℂ)) :
      Set C(SpinConfiguration N, ℂ)) := by
  let B := StarAlgebra.adjoin ℂ (jointMonoid D : Set C(SpinConfiguration N, ℂ))
  have hb : B.SeparatesPoints := by
    intro σ τ hne
    obtain ⟨p, q, hpq⟩ := joint_separates D σ τ hne
    have hm : jointMap D p q ∈ B := StarAlgebra.subset_adjoin _ _ ⟨p, q, rfl⟩
    exact ⟨_, ⟨_, hm, rfl⟩, hpq⟩
  have hs : B.toSubalgebra.toSubmodule =
      Submodule.span ℂ (jointMonoid D : Set C(SpinConfiguration N, ℂ)) := by
    unfold B
    rw [StarAlgebra.adjoin_eq_span,
      Set.union_eq_self_of_subset_right (joint_star D), Submonoid.closure_eq]
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hs]
  exact congrArg (fun S : StarSubalgebra ℂ C(SpinConfiguration N, ℂ) =>
    S.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hb)

private def complexReading (μ : ProbabilityMeasure (SpinConfiguration N)) :
    C(SpinConfiguration N, ℂ) →L[ℂ] ℂ := by
  let L : C(SpinConfiguration N, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ σ, f σ ∂μ.toMeasure
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
  exact L.mkContinuous (μ.toMeasure.real Set.univ) fun f =>
    (norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
      (Filter.Eventually.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm _ _)

public theorem eq_of_joint {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : ∀ p q : Letters Site, (∫ σ, joint D p q σ ∂μ.toMeasure) =
      ∫ σ, joint D p q σ ∂ν.toMeasure) : μ = ν := by
  have he : complexReading μ = complexReading ν := by
    apply ContinuousLinearMap.ext_on (dense_joint D)
    rintro _ ⟨p, q, rfl⟩
    exact h p q
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hc := DFunLike.congr_fun he
    (⟨fun σ => (f σ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ :
      C(SpinConfiguration N, ℂ))
  change (∫ σ, (f σ : ℂ) ∂μ.toMeasure) = ∫ σ, (f σ : ℂ) ∂ν.toMeasure at hc
  rwa [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
