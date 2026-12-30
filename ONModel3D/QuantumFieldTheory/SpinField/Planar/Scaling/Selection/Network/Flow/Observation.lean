module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Package
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! An injective response on a finite-dimensional column is already detected by as many individual entries as there are columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Module

variable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}

/-- Choose a square system of unweighted entry readings. This also
applies when the column space has dimension zero. -/
theorem select_entries (M : (Fin r → ℝ) →L[ℝ] Table.Map Ω) (hM : Function.Injective M) :
    ∃ (w : Fin r → Ω) (J : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)),
      (entries (fun _ => 1) w).comp M = J.toContinuousLinearMap := by
  let f : Ω → Dual ℝ (Fin r → ℝ) := fun t => ((Table.eval t).comp M).toLinearMap
  have hs : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    apply hx
    apply hM
    rw [map_zero]
    exact Table.ext fun t => h _ ⟨t,rfl⟩
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  rw [hs,finrank_top,Subspace.dual_finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb
  obtain ⟨b,hb,hspan,_⟩ := hb
  choose w hw using hb
  let T := (entries (fun _ => 1) w).comp M
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let L := Dual.eval ℝ (Fin r → ℝ) x
    have hker : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      rw [← hw j]
      refine LinearMap.mem_ker.mpr ?_
      have he : entries (fun _ => 1) w (M x) j = 0 := congrFun hx j
      rw [entries_apply,one_mul] at he
      exact he
    apply hM
    rw [map_zero]
    exact Table.ext fun t => LinearMap.mem_ker.mp (hker (show f t ∈ _ by rw [hspan]; trivial))
  exact ⟨w,(LinearEquiv.ofInjectiveEndo T.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

/-- An arbitrary probe of the response may be used to certify the
injectivity required by the entry selection. -/
theorem select_of_detector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : (Fin r → ℝ) →L[ℝ] Table.Map Ω} {D : Table.Map Ω →L[ℝ] E}
    {J : (Fin r → ℝ) ≃L[ℝ] E} (h : D.comp M = J.toContinuousLinearMap) :
    ∃ (w : Fin r → Ω) (P : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ)),
      (entries (fun _ => 1) w).comp M = P.toContinuousLinearMap := by
  have hj : Function.Injective (D.comp M) := by rw [h]; exact J.injective
  exact select_entries M fun _ _ he => hj (congrArg D he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
