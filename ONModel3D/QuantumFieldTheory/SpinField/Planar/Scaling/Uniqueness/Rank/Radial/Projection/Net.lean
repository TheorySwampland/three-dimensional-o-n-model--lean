module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Slice

/-!
# Uniform finite approximation of a moving low band

The finite list consists of fixed coefficients on the original
preparations. Only the auxiliary coordinate frame uses projections.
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

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : Submodule ℝ F} [FiniteDimensional ℝ W] {v : I → F}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {a : κ → I →₀ ℝ} {ε : ℝ}

theorem Stable.in_span (h : Stable W v a ε) {y : F} (hy : y ∈ W) :
    y ∈ Submodule.span ℝ (range (fun i => (columns W v a i).val)) := by
  have hz : (⟨y,hy⟩ : W) ∈ Submodule.span ℝ (range (columns W v a)) := by
    rw [h.span]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hz
  apply (mem_span_range_iff_exists_fun ℝ).mpr
  exact ⟨c,by simpa only [coe_sum,coe_smul_of_tower] using congrArg Subtype.val hc⟩

end

def Approximates {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Submodule ℝ F) (u : I → F) (s : Finset (I →₀ ℝ)) (ε : ℝ) : Prop :=
  ∀ v ∈ W, ‖v‖ ≤ 1 → ∃ a ∈ s, ‖combine u a - v‖ < ε

theorem Approximates.mono {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W V : Submodule ℝ F} {u : I → F} {s : Finset (I →₀ ℝ)} {ε : ℝ}
    (h : Approximates W u s ε) (hw : V ≤ W) : Approximates V u s ε :=
  fun v hv => h v (hw hv)

namespace Family

variable [∀ x, CompleteSpace (E x)] {ε : ℝ}

theorem cover (h : Family T C u) (hr : L < M)
    (hg : ∀ x, low (T x) (C x) L = low (T x) (C x) M)
    (p : X) (hk : ∀ᶠ x in 𝓝 p, finrank ℝ (low (T p) (C p) L) =
      finrank ℝ (low (T x) (C x) L)) (hε : 0 < ε) :
    ∃ s : Finset (I →₀ ℝ), ∀ᶠ x in 𝓝 p, Approximates (low (T x) (C x) L) (u x) s ε := by
  let W := fun x => low (T x) (C x) L
  let : ∀ x, FiniteDimensional ℝ (W x) := h.low_dim L
  let b := stdOrthonormalBasis ℝ (W p)
  have hp := h.separates p
  have hle : W p ≤ C p := inf_le_left
  obtain ⟨t⟩ := hp.table (h.closed p) (h.mem p) hle b one_pos
  let v := fun x i => (columns (W x) (u x) t.row i).val
  let w := fun x a => combine (u x) a
  have hv (i j) : Continuous (fun x => ⟪v x i,v x j⟫_ℝ) :=
    h.low_pair hr hg (t.row i) (t.row j)
  have ho : Orthonormal ℝ (v p) := by
    have he : v p = (W p).subtypeₗᵢ ∘ b := funext fun i => congrArg Subtype.val (t.projection i)
    rw [he]
    exact b.orthonormal.comp_linearIsometry _
  have hw (a i) : Continuous (fun x => ⟪w x a,v x i⟫_ℝ) := by
    refine (h.low_pair hr hg a (t.row i)).congr fun x => ?_
    exact (W x).inner_orthogonalProjectionOnto_eq_of_mem_right _ _
  have ha (c) : ∃ a, ‖w p a - Fintype.linearCombination ℝ (v p) c‖ < ε := by
    have hm : Fintype.linearCombination ℝ (v p) c ∈ W p := by
      rw [Fintype.linearCombination_apply]
      exact (W p).sum_mem fun i _ => (W p).smul_mem _ (columns (W p) (u p) t.row i).property
    obtain ⟨a,_,he⟩ := hp.approximate (h.closed p) (h.mem p) hle ⟨_,hm⟩ hε
    exact ⟨a,he⟩
  obtain ⟨s,hs⟩ := cover_basis hv ho h.total_norm hw ha
  have hn := h.near hr hg p b t (by simpa only [Fintype.card_fin] using hk)
  refine ⟨s,?_⟩
  filter_upwards [hs,hn] with x hs' hx
  exact fun y hy => hs' y (hx.in_span hy)

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
