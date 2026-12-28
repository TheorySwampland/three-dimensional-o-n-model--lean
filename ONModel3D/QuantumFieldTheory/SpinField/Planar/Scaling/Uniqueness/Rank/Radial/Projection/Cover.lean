module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Coordinate

/-!
# Local finite covers of energy directions

One finite collection of rows works simultaneously for every unit
vector of the moving band. For a vector of prescribed energy the heat
residual is small in the ambient Hilbert space.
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

variable [∀ x, CompleteSpace (E x)] {p : X} {k : ℕ} {ε : ℝ}

theorem Family.cover_local (h : Family T C u) (hr : L < M)
    (hs : ∀ᶠ x in 𝓝 p, x ∈ slice T C L M k) (he : 0 < ε) :
    ∃ s : Finset (I →₀ ℝ), ∀ᶠ x in 𝓝 p, Approximates (low (T x) (C x) L) (u x) s ε := by
  let S := slice T C L M k
  have hp : p ∈ S := hs.self_of_nhds
  have hg (x : S) : low (T x) (C x) L = low (T x) (C x) M := by
    let := h.finite x M
    exact low_eq hr.le (x.property.1.trans x.property.2.symm)
  obtain ⟨s,h'⟩ := (h.restrict S).cover hr hg ⟨p,hp⟩
    (.of_forall fun x => hp.1.trans x.property.1.symm) he
  refine ⟨s,?_⟩
  rw [← map_nhds_subtypeVal_eq_nhds hp hs,eventually_map]
  exact h'

theorem residual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →L[ℝ] V} (ht : Cut.Heat A) (hL : 0 ≤ L) {x : V} (hx : x ∈ level A L) (v : V) :
    ‖A v - Real.exp (-L) • v‖ ≤ 2 * ‖v - x‖ := by
  have hz : A x = Real.exp (-L) • x := Module.End.mem_eigenspace_iff.mp hx
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  have hm : A v - Real.exp (-L) • v = A (v-x) - Real.exp (-L) • (v-x) := by
    rw [map_sub,hz,smul_sub]
    abel
  rw [hm,two_mul]
  refine (norm_sub_le ..).trans (add_le_add ((A.le_of_opNorm_le ht.contraction _).trans_eq (one_mul _)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) he

def CoversLevel (T : ∀ x, E x →L[ℝ] E x) (C : ∀ x, Submodule ℝ (E x))
    (u : ∀ x, I → E x) (L : ℝ) (p : X) : Prop :=
  ∀ ε > (0:ℝ), ∃ s : Finset (I →₀ ℝ), ∀ᶠ x in 𝓝 p,
    ∀ v ∈ C x ⊓ level (T x) L, ‖v‖ ≤ 1 →
      ∃ c ∈ s, combine (u x) c ∈ C x ∧ ‖combine (u x) c - v‖ < ε ∧
        ‖T x (combine (u x) c) - Real.exp (-L) • combine (u x) c‖ < ε

theorem Family.cover_level (h : Family T C u) (hL : 0 ≤ L) (hr : L < M)
    (hs : ∀ᶠ x in 𝓝 p, x ∈ slice T C L M k) :
    CoversLevel T C u L p := by
  intro δ hδ
  obtain ⟨s,h'⟩ := h.cover_local hr hs (half_pos hδ)
  refine ⟨s,?_⟩
  filter_upwards [h'] with x hx v hv hn
  obtain ⟨c,hc,hd⟩ := hx v ⟨hv.1,level_le_band le_rfl hv.2⟩ hn
  refine ⟨c,hc,combine_mem (h.mem x) _,hd.trans (half_lt_self hδ),?_⟩
  exact (residual (h.heat x) hL hv.2 _).trans_lt (by linarith only [hd])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
