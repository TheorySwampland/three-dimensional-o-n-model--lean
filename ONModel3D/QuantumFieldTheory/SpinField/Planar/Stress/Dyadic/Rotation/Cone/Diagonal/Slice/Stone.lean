module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Definition
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Continuity in the transverse momentum by testing all polynomials -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open scoped Pointwise

theorem dense_monomial : Dense (Submodule.span ℂ (Set.range monomial) :
    Set C(UnitInterval,ℂ)) := by
  let v := monomial 1
  have hs : star v = v := by
    apply ContinuousMap.ext
    intro u
    simp [v,monomial]
  have hpow : (fun n : ℕ => v^n) = monomial := by
    funext n
    apply ContinuousMap.ext
    intro u
    simp [v,monomial]
  let S := StarAlgebra.adjoin ℂ ({v} : Set C(UnitInterval,ℂ))
  have hv : v ∈ S := StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _)
  have he : S.SeparatesPoints := by
    intro a b hab
    refine ⟨_,⟨v,hv,rfl⟩,?_⟩
    simpa only [v,monomial, ContinuousMap.coe_mk,pow_one, ne_eq,
      Complex.ofReal_inj] using (Subtype.coe_ne_coe.mpr hab)
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S he
  have hspan : S.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range monomial) := by
    unfold S
    rw [StarAlgebra.adjoin_eq_span, Set.star_singleton, hs, Set.union_self,
      ← Submonoid.powers_eq_closure, Submonoid.coe_powers, hpow]
  rw [← hspan]
  intro g
  change g ∈ S.topologicalClosure
  rw [hd]
  exact StarSubalgebra.mem_top

theorem continuous_test {V : ℝ → C(UnitInterval,ℂ) →L[ℂ] ℂ} {B : ℝ}
    (hV : ∀ p, ‖V p‖ ≤ B)
    (hm : ∀ n : ℕ, Continuous (fun p => V p (monomial n))) (g : C(UnitInterval,ℂ)) :
    Continuous (fun p => V p g) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (dense_monomial g)
  have hc (u) (hn : u ∈ Submodule.span ℂ (Set.range monomial)) :
      Continuous (fun p => V p u) := by
    induction hn using Submodule.span_induction with
    | mem y hy => obtain ⟨m,rfl⟩ := hy; exact hm m
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ ha hb => simp only [map_add]; exact ha.add hb
    | smul c _ _ h => simp only [map_smul]; exact h.const_smul c
  have hu : TendstoUniformly (fun n p => V p (f n)) (fun p => V p g) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have hs := (ht.const_sub g).norm.const_mul B
    rw [sub_self, norm_zero, mul_zero] at hs
    filter_upwards [hs.eventually_lt_const hε] with n hn p
    rw [dist_eq_norm, ← map_sub]
    exact ((V p).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right
      (hV p) (norm_nonneg _)).trans_lt hn)
  exact hu.continuous (Eventually.of_forall fun n => hc _ (hf n)).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
