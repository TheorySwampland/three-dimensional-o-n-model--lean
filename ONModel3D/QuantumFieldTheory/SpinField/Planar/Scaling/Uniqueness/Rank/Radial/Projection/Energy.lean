module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Detect

/-!
# Exact energy bases in the detected sector

An arbitrary bounded energy interval may be open at either endpoint.
This includes both the cubic eigenspace and the entire band below it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

open Selection.Threshold Selection.Threshold.Transport Module.End

variable {T : E →L[ℝ] E} {D : Set ℝ}

theorem Separates.invariant [CompleteSpace E] (h : Separates C u)
    (hc : IsClosed (C : Set E)) (hu : Cut.cyclic T u ≤ C) (x : E) (hx : x ∈ C) : T x ∈ C := by
  have hle : C ≤ Cut.cyclic T u := by
    rw [← h.closed_span hc (fun i => hu (Cut.initial_mem T u i))]
    exact topologicalClosure_minimal _ (span_le.mpr (range_subset_iff.mpr
      (Cut.initial_mem T u))) (isClosed_topologicalClosure _)
  exact hu (Cut.cyclic_invariant T u x (hle hx))

def layer (T : E →L[ℝ] E) (C : Submodule ℝ E) (D : Set ℝ) : Submodule ℝ E :=
  C ⊓ ⨆ a : D, level T a

theorem singleton (T : E →L[ℝ] E) (C : Submodule ℝ E) (a : ℝ) :
    layer T C {a} = C ⊓ level T a := by
  unfold layer
  congr 1
  exact le_antisymm (iSup_le fun d => le_of_eq (congrArg (level T) (mem_singleton_iff.mp d.property)))
    (le_iSup (fun d : ({a} : Set ℝ) => level T d) ⟨a,rfl⟩)

theorem layer_le_band (T : E →L[ℝ] E) (C : Submodule ℝ E) {L : ℝ} (h : D ⊆ Iic L) :
    layer T C D ≤ band T L :=
  inf_le_of_right_le (iSup_le fun a => level_le_band (h a.property))

theorem layer_finite (T : E →L[ℝ] E) (C : Submodule ℝ E) {L : ℝ} (h : D ⊆ Iic L)
    [FiniteDimensional ℝ (band T L)] : FiniteDimensional ℝ (layer T C D) :=
  finiteDimensional_of_le (layer_le_band T C h)

theorem layer_invariant (hc : ∀ x ∈ C, T x ∈ C) : ∀ x ∈ layer T C D,
    T.toLinearMap x ∈ layer T C D := by
  let B := ⨆ d : D, level T d
  have he : B ≤ B.comap T.toLinearMap := by
    refine iSup_le fun d x hx => ?_
    change T.toLinearMap x ∈ B
    rw [mem_eigenspace_iff.mp hx]
    exact B.smul_mem _ ((le_iSup (fun d : D => level T d) d) hx)
  exact fun x hx => ⟨hc x hx.1,he hx.2⟩

theorem energy_of_mem (ht : Cut.Heat T) {v : E} (hv : v ∈ layer T C D)
    (hne : v ≠ 0) {a : ℝ} (he : v ∈ eigenspace T.toLinearMap a) :
    ∃ d : ℝ, d ∈ D ∧ 0 ≤ d ∧ v ∈ level T d := by
  have hi : ∃ d : D, Real.exp (-d.val) = a := by
    by_contra h
    have hle : (⨆ d : D, level T d) ≤ (eigenspace T.toLinearMap a)ᗮ := by
      refine iSup_le fun d => ?_
      exact ht.symmetric.orthogonalFamily_eigenspaces.pairwise (fun e => h ⟨d,e⟩)
    exact hne (inner_self_eq_zero.mp ((hle hv.2) _ he))
  obtain ⟨d,hd⟩ := hi
  have hm : v ∈ level T d := by rwa [level,hd]
  have ha := (ht.range he hne).2
  rw [← hd,Real.exp_le_one_iff,neg_nonpos] at ha
  exact ⟨_,d.property,ha,hm⟩

theorem energy_basis (ht : Cut.Heat T) (hc : ∀ x ∈ C, T x ∈ C)
    [FiniteDimensional ℝ (layer T C D)] :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ (layer T C D))) ℝ (layer T C D),
      ∃ d : Fin (finrank ℝ (layer T C D)) → ℝ,
      ∀ i, d i ∈ D ∧ 0 ≤ d i ∧ (b i).val ∈ level T (d i) := by
  let A := ht.symmetric.restrict_invariant (layer_invariant (D := D) hc)
  let b := A.eigenvectorBasis rfl
  have he (i) : (b i).val ∈ eigenspace T.toLinearMap (A.eigenvalues rfl i) :=
    mem_eigenspace_iff.mpr (congrArg Subtype.val (A.apply_eigenvectorBasis rfl i))
  choose d hd using fun i => energy_of_mem ht (b i).property
    (fun h => b.orthonormal.ne_zero i (Subtype.ext h)) (he i)
  exact ⟨b,d,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
