module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Compression
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Complex unitary endomorphisms have an eigenbasis with eigenvalues on the unit circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T : Module.End ℂ E}

theorem semisimple (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) : T.IsSemisimple := by
  rw [Module.End.isSemisimple_iff]
  intro p hp
  have hi : Function.Injective T := (T.isometryOfInner hT).injective
  have he : p.map T = p := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.mpr ((T.mem_invtSubmodule).mp hp))
    (p.equivMapOfInjective T hi).finrank_eq.symm
  refine ⟨pᗮ, (T.mem_invtSubmodule).mpr ?_, p.isCompl_orthogonal⟩
  intro x hx
  apply (p.mem_orthogonal (T x)).mpr
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp (show y ∈ p.map T from he.symm ▸ hy)
  rw [hT]
  exact (p.mem_orthogonal x).mp hx z hz

theorem eigenbasis (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ)
    {I : Type} [Fintype I] (hI : Module.finrank ℂ E = Fintype.card I) :
    ∃ (b : Module.Basis I ℂ E) (z : I → ℂ), (∀ i, ‖z i‖ = 1) ∧ ∀ i, T (b i) = z i • b i := by
  let s := ⋃ z : ℂ, (T.eigenspace z : Set E)
  have hs : Submodule.span ℂ s = ⊤ := by
    simp only [s, Submodule.span_iUnion, Submodule.span_eq,
      (semisimple hT).iSup_eigenspace_eq_top]
  obtain ⟨v, hv, hspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ s
  let e := Fintype.equivFinOfCardEq (hI.symm.trans ((finrank_top ℂ E).symm.trans
    (congrArg (fun p : Submodule ℂ E => Module.finrank ℂ p) hs.symm)))
  let b := (Module.Basis.mk hlin (hspan.trans hs).ge).reindex e.symm
  have he (i : I) : ∃ z : ℂ, T (b i) = z • b i := by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hv (e i))
    refine ⟨z, Module.End.mem_eigenspace_iff.mp ?_⟩
    rw [show b i = v (e i) by simp [b]]
    exact hz
  choose z hz using he
  refine ⟨b, z, fun i => ?_, hz⟩
  have h : ‖T (b i)‖ = ‖b i‖ := (T.isometryOfInner hT).norm_map _
  rw [hz, norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (b.ne_zero i)) (h.trans (one_mul _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
