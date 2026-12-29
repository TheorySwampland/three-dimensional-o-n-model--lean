module

public import UniqueCFT.Field.Spectrum.Gram
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A Gram isometry extends by zero off the closed span.
No totality assertion is needed for the specified family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open UniqueCFT.GNS.Spectrum.Wick

variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem extend {v : ι → E} {w : ι → H} (h : SameGram v w) :
    ∃ U : E →L[ℂ] H, ‖U‖ ≤ 1 ∧ ∀ i, U (v i) = w i := by
  let g := Finsupp.linearCombination ℂ v
  let k := Finsupp.linearCombination ℂ w
  let L := g.range.topologicalClosure
  have : CompleteSpace L := g.range.isClosed_topologicalClosure.completeSpace_coe
  have hL (x) : g x ∈ L := g.range.le_topologicalClosure (LinearMap.mem_range_self g x)
  let f := g.codRestrict L hL
  have hd : DenseRange f := by
    intro y
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hy : (y:E) ∈ closure (Set.range g) := by
      change (y:E) ∈ closure (g.range : Set E)
      rw [← Submodule.topologicalClosure_coe]
      exact y.property
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨f x,⟨x,rfl⟩,hx⟩
  have hn (x) : ‖k x‖ ≤ 1 * ‖f x‖ := (h.norm x).le.trans_eq (one_mul _).symm
  let J := k.extendOfNorm f
  let U := J.comp L.orthogonalProjectionOnto
  have hu : ‖U‖ ≤ 1 := by
    have hj : ‖J‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hd zero_le_one hn
    exact (J.opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) L.orthogonalProjectionOnto_norm_le).trans hj)
  refine ⟨U,hu,?_⟩
  have he (x) : U (g x) = k x := by
    change J (L.orthogonalProjectionOnto (f x).val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq hd ⟨1,hn⟩ x
  intro i
  simpa only [g,k,Finsupp.linearCombination_single,one_smul] using he (Finsupp.single i 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
