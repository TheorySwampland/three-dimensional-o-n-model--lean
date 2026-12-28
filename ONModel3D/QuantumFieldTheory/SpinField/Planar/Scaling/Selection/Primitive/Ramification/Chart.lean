module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Wedge
public import UniqueCFT.Analysis.Rigidity.Approx.ConvShear
public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename
public import Mathlib.Logic.Equiv.Option

/-! Every finite generically separable equation over a complex formal
base has a full set of roots after an analytic choice of coordinates
and a monomial substitution with independent exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open Polynomial Selection.Projection
open UniqueCFT.Rigidity.Approx (shear Conv)

variable {β : Type} [Fintype β]

def Chart (p : Polynomial (Formal β)) : Prop :=
  ∃ (γ : Type) (_ : Fintype γ) (b : Formal β ≃ₐ[ℂ] Formal γ)
    (m : γ → γ →₀ ℕ) (h0 : ∀ i, m i ≠ 0) (z : Fin p.natDegree → Formal γ),
    (∀ i, Conv (b.symm (MvPowerSeries.X i))) ∧ Function.Injective (exponent m) ∧
    Function.Injective z ∧ ∀ i, p.eval₂
      ((monomialTarget m h0).comp b.toAlgHom).toRingHom (z i) = 0

theorem chart_empty [IsEmpty β] (p : Polynomial (Formal β)) (hp : p.Monic)
    (hr : resultant p p.derivative ≠ 0) : Chart p := by
  classical
  let g : Formal β →+* ℂ := MvPowerSeries.constantCoeff
  let j : ℂ →+* Formal β := MvPowerSeries.C
  have hg (x : Formal β) : j (g x) = x := by
    obtain ⟨c,rfl⟩ := MvPowerSeries.C_surjective x
    exact congrArg j (MvPowerSeries.constantCoeff_C c)
  have hi : Function.Injective g := Function.LeftInverse.injective hg
  let q := p.map g
  have hs : q.Separable := separable_of_regular p hp g ((map_eq_zero_iff _ hi).not.mpr hr)
  have hn : Fintype.card (q.rootSet ℂ) = p.natDegree :=
    (card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans (hp.natDegree_map g)
  let b := Fintype.equivOfCardEq (show Fintype.card (Fin p.natDegree) =
    Fintype.card (q.rootSet ℂ) by rw [Fintype.card_fin,hn])
  let m : β → β →₀ ℕ := fun i => isEmptyElim i
  have h0 : ∀ i, m i ≠ 0 := fun i => isEmptyElim i
  let v := (monomialTarget m h0).comp (AlgEquiv.refl : Formal β ≃ₐ[ℂ] Formal β).toAlgHom
  have he : v.toRingHom = j.comp g := by
    apply RingHom.ext
    intro x
    obtain ⟨c,rfl⟩ := MvPowerSeries.C_surjective x
    exact (v.commutes c).trans (hg _).symm
  refine ⟨β,inferInstance,AlgEquiv.refl,m,h0,fun i => j (b i).val,fun i => isEmptyElim i,
    fun _ _ _ => Subsingleton.elim _ _,?_,fun i => ?_⟩
  · exact fun _ _ h => b.injective (Subtype.ext (MvPowerSeries.C.injective h))
  have hv : p.eval₂ g (b i).val = 0 := by
    rw [← eval_map]
    exact aeval_eq_zero_of_mem_rootSet (b i).property
  change p.eval₂ v.toRingHom _ = 0
  rw [he,← hom_eval₂,hv,map_zero]

theorem chart_nonempty [Nonempty β] (p : Polynomial (Formal β)) (hp : p.Monic)
    (hr : resultant p p.derivative ≠ 0) : Chart p := by
  classical
  obtain ⟨a⟩ : Nonempty β := inferInstance
  let δ := {i : β // i ≠ a}
  let e : β ≃ Option δ := (Equiv.optionSubtypeNe a).symm
  let f := MvPowerSeries.renameEquiv ℂ e
  let q := p.map f.toAlgHom.toRingHom
  have hq : q.Monic := hp.map _
  have hif : Function.Injective f.toAlgHom.toRingHom := f.injective
  have hd : resultant q q.derivative ≠ 0 := by
    unfold q
    rw [derivative_map,natDegree_map_eq_of_injective hif,
      natDegree_map_eq_of_injective hif,resultant_map_map]
    exact (map_eq_zero_iff _ hif).not.mpr hr
  obtain ⟨s,hs⟩ := regular_axis q hq hd
  obtain ⟨d,h,M,z,hz,hz0⟩ := split_wedge _ (hq.map _) hs
  let b := f.trans (shear s)
  let m := axis (β := δ) d M
  have h0 : ∀ i, m i ≠ 0 := axis_nonzero d M h
  refine ⟨Option δ,inferInstance,b,m,h0,?_⟩
  have hn : (q.map (shear s).toAlgHom.toRingHom).natDegree = p.natDegree :=
    (hq.natDegree_map _).trans (hp.natDegree_map _)
  rw [← hn]
  refine ⟨z,fun i => ((Conv.X i).unshear s).rename e.symm,axis_injective d M h,hz,fun i => ?_⟩
  have hl := hz0 i
  unfold q at hl
  rw [eval₂_map,eval₂_map] at hl
  exact hl

theorem chart (p : Polynomial (Formal β)) (hp : p.Monic)
    (hs : (p.map (algebraMap (Formal β) (FractionRing (Formal β)))).Separable) :
    Chart p := by
  have hr := discriminant_ne_zero p _ (IsFractionRing.injective _ _) hs
  cases isEmpty_or_nonempty β with
  | inl _ => exact chart_empty p hp hr
  | inr _ => exact chart_nonempty p hp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
