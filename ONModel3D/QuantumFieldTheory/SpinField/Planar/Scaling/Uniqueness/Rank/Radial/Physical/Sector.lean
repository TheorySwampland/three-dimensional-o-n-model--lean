module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Physical

/-! Restrict heat to the closed preparation sector. The projections of
all ambient eigenvectors are still total there, including at eigenvalues
outside any given finite band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family

open Submodule Set Module Module.End
open Selection.Threshold Selection.Threshold.Transport
open scoped InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    (h : Family T C u)

include h

def sector (x : X) : C x →L[ℝ] C x := (T x).restrict (h.invariant x)

def preparation (x : X) (i : I) : C x := ⟨u x i,h.mem x i⟩

theorem coe_power (x : X) (n : ℕ) (v : C x) :
    ((h.sector x ^ n) v : E x) = (T x ^ n) (v : E x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact congrArg (T x) ih

theorem sector_finite (x : X) (L : ℝ) : FiniteDimensional ℝ (band (h.sector x) L) := by
  let := h.finite x L
  have hle : band (h.sector x) L ≤ (band (T x) L).comap (C x).subtype := by
    refine iSup_le fun d v hv => level_le_band d.property ?_
    exact mem_eigenspace_iff.mpr (congrArg (C x).subtype (mem_eigenspace_iff.mp hv))
  let f := ((C x).subtype.comp (band (h.sector x) L).subtype).codRestrict (band (T x) L)
    (fun v => hle v.property)
  exact FiniteDimensional.of_injective f fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (band (T x) L).subtype he))

variable [∀ x, CompleteSpace (E x)]

theorem sector_heat (x : X) : Cut.Heat (h.sector x) := by
  let := (h.closed x).completeSpace_coe
  have hs : (h.sector x).toLinearMap.IsSymmetric :=
    fun v w => (h.heat x).symmetric (v : E x) (w : E x)
  refine ⟨hs,ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => (T x).le_of_opNorm_le (h.heat x).contraction (v : E x)),?_⟩
  let P := (C x).orthogonalProjectionOnto
  have hp : Function.Surjective P :=
    fun v => ⟨v,Subtype.ext (starProjection_eq_self_iff.mpr v.property)⟩
  have hd := hp.denseRange.dense_image P.continuous (h.heat x).total
  refine hd.mono (show (⨆ t, eigenspace (T x).toLinearMap t).map P.toLinearMap ≤ _ from ?_)
  rw [Submodule.map_iSup]
  refine iSup_mono fun t => ?_
  rintro _ ⟨v,hv,rfl⟩
  have he : T x v = t • v := mem_eigenspace_iff.mp hv
  refine mem_eigenspace_iff.mpr (ext_inner_right ℝ fun w => ?_)
  change ⟪(h.sector x).toLinearMap (P v),w⟫_ℝ = ⟪t • P v,w⟫_ℝ
  rw [hs,real_inner_smul_left,inner_orthogonalProjectionOnto_eq_of_mem_right,
    inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪v,(T x).toLinearMap w⟫_ℝ = _
  rw [← (h.heat x).symmetric,ContinuousLinearMap.coe_coe,he,real_inner_smul_left]

theorem sector_family :
    Family h.sector (fun _ => ⊤) h.preparation where
  heat := h.sector_heat
  finite := h.sector_finite
  closed _ := isClosed_univ
  invariant _ _ _ := mem_top
  mem _ _ := mem_top
  separates x v _ hv := Subtype.ext (h.separates x v v.property hv)
  moments n i j := (h.moments n i j).congr fun x =>
    congrArg (fun z => ⟪z,u x j⟫_ℝ) (h.coe_power x n (h.preparation x i)).symm

omit [∀ x, CompleteSpace (E x)] in
theorem sector_rank (x : X) :
    finrank ℝ ↥((⊤ : Submodule ℝ (C x)) ⊓ level (h.sector x) 3) =
      finrank ℝ ↥(C x ⊓ level (T x) 3) := by
  have he : level (h.sector x) 3 = (level (T x) 3).comap (C x).subtype := by
    ext v
    rw [mem_comap,level,level,mem_eigenspace_iff,mem_eigenspace_iff,Subtype.ext_iff]
    rfl
  let V := (⊤ : Submodule ℝ (C x)) ⊓ level (h.sector x) 3
  have hm : V.map (C x).subtype = C x ⊓ level (T x) 3 := by
    rw [show V = ⊤ ⊓ level (h.sector x) 3 from rfl,he,← map_inf_eq_map_inf_comap,Submodule.map_top,range_subtype]
  rw [← hm]
  exact (equivMapOfInjective (C x).subtype (C x).subtype_injective V).finrank_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
end
