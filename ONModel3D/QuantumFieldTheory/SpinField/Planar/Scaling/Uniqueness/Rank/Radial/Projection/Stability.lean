module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stable projection tables on a fixed-rank spectral slice

After choosing the finite list at one law, the same combinations
still form a projected basis nearby. The Gram determinant stays
bounded away from zero, and every tail keeps the initial tolerance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    {L M : ℝ}

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : ℝ}

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def columns (W : Submodule ℝ F) [FiniteDimensional ℝ W] (u : I → F) (r : κ → I →₀ ℝ) :
    κ → W := fun i => W.orthogonalProjectionOnto (combine u (r i))

structure Stable (W : Submodule ℝ F) [FiniteDimensional ℝ W] (u : I → F)
    (r : κ → I →₀ ℝ) (ε : ℝ) : Prop where
  determinant : 1/2 < (Matrix.gram ℝ (columns W u r)).det
  span : Submodule.span ℝ (range (columns W u r)) = ⊤
  tail : ∀ i, ‖combine u (r i) - W.starProjection (combine u (r i))‖ < ε

theorem Stable.basis {W : Submodule ℝ F} [FiniteDimensional ℝ W] {u : I → F}
    {r : κ → I →₀ ℝ} (h : Stable W u r ε) :
    ∃ b : Basis κ ℝ W, ∀ i, b i = columns W u r i := by
  have hi := Matrix.linearIndependent_of_det_gram_ne_zero
    (lt_trans (by norm_num : (0:ℝ) < 1/2) h.determinant).ne'
  exact ⟨Basis.mk hi h.span.ge,Basis.mk_apply _ _⟩

end

namespace Family

variable [∀ x, FiniteDimensional ℝ (low (T x) (C x) L)]

theorem near (h : Family T C u) (hr : L < M)
    (hg : ∀ x, low (T x) (C x) L = low (T x) (C x) M)
    (p : X) (b : OrthonormalBasis κ ℝ (low (T p) (C p) L))
    (t : Table (u p) (low (T p) (C p) L) b ε)
    (hk : ∀ᶠ x in 𝓝 p, Fintype.card κ = finrank ℝ (low (T x) (C x) L)) :
    ∀ᶠ x in 𝓝 p, Stable (low (T x) (C x) L) (u x) t.row ε := by
  let W := fun x => low (T x) (C x) L
  let G := fun x => Matrix.gram ℝ (columns (W x) (u x) t.row)
  have hG : Continuous G :=
    continuous_matrix fun i j => h.low_pair hr hg (t.row i) (t.row j)
  have he : G p = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr (by
    rw [show columns (W p) (u p) t.row = b from funext t.projection]
    exact b.orthonormal)
  have hd : ∀ᶠ x in 𝓝 p, 1/2 < (G x).det :=
    hG.matrix_det.continuousAt.eventually (lt_mem_nhds (by norm_num [he]))
  have hf : ∀ᶠ x in 𝓝 p, ∀ i, ‖combine (u x) (t.row i) -
      (W x).starProjection (combine (u x) (t.row i))‖ < ε := by
    refine eventually_all.mpr fun i => (h.tail hr hg (t.row i)).continuousAt.eventually
      (gt_mem_nhds ?_)
    change ‖combine (u p) (t.row i) - ((W p).orthogonalProjectionOnto
      (combine (u p) (t.row i))).val‖ < ε
    rw [t.projection]
    exact t.close i
  filter_upwards [hd,hf,hk] with x h₁ h₂ h₃
  refine ⟨h₁,?_,h₂⟩
  exact (Matrix.linearIndependent_of_det_gram_ne_zero
    (lt_trans (by norm_num : (0:ℝ) < 1/2) h₁).ne').span_eq_top_of_card_eq_finrank' h₃

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
