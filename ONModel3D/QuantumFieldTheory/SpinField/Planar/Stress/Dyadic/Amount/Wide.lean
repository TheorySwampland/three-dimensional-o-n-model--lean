module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Locate

/-!
# A single enlarged table at an inserted mark

The old table contains all windows of the opposite color and all
earlier windows of the inserted color inside radius five hundred
times the common width. The added mark is the only new label. An
opposite-color window can always be found by rounding in that
window's own frame.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) {ω : Sample} {i j k : Label}

def larger : Nets :=
  { N with
    width := 5 * N.width
    covers := fun b => by linarith [N.covers b,N.width_four] }

theorem larger_depth (b : Bool) : N.larger.depth b = 5 * N.depth b := by
  change 5 * N.width / N.length b = 5 * (N.width / N.length b)
  ring

theorem larger_reach : N.larger.reach ≤ 5 * N.reach := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, Nat.cast_ofNat]
  change 102 * (5 * N.width) ≤ 5 * (⌈102 * N.width⌉₊ : ℝ)
  linarith [Nat.le_ceil (102 * N.width)]

theorem larger_mem :
    j ∈ N.larger.cut ω k ↔ radius (N.point ω j - N.point ω k) ≤ 500 * N.width := by
  rw [mem_cut]
  change _ ≤ 100 * (5 * N.width) ↔ _
  rw [show 100 * (5 * N.width) = 500 * N.width by ring]
  rfl

theorem cut_subset_larger (hi : i ∈ N.cut ω k) :
    N.cut ω i ⊆ N.larger.cut ω k := by
  intro j hj
  rw [larger_mem]
  have h₁ := (Scaling.Collision.norm_le_radius _).trans (N.mem_cut.mp hj)
  have h₂ := (Scaling.Collision.norm_le_radius _).trans (N.mem_cut.mp hi)
  refine (Scaling.Collision.Ring.radius_le_two_norm _).trans ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub (N.point ω j) (N.point ω i) (N.point ω k),
    N.width_four]

def patch (ω : Sample) (k : Label) : Finset Label :=
  (N.larger.cut ω k).filter fun j => j.1 ≠ k.1 ∨ priority ω j < priority ω k

theorem mem_patch : j ∈ N.patch ω k ↔
    j ∈ N.larger.cut ω k ∧ (j.1 ≠ k.1 ∨ priority ω j < priority ω k) :=
  Finset.mem_filter

theorem not_mem_patch (ω : Sample) (k : Label) : k ∉ N.patch ω k := by
  simp [mem_patch]

theorem patch_subset (ω : Sample) (k : Label) :
    insert k (N.patch ω k) ⊆ N.larger.cut ω k :=
  Finset.insert_subset (N.larger.cut_self ω k) (Finset.filter_subset _ _)

private theorem nearby (ω : Sample) (k : Label) (b : Bool) :
    ∃ j : Site, (b,j) ∈ N.larger.cut ω k := by
  let L := N.frame ω.1 b
  let x := (side ω b).1.1 - L.symm (N.point ω k)
  refine ⟨-nearest x, N.larger_mem.mpr ?_⟩
  have he : N.point ω (b,-nearest x) - N.point ω k = L (phase x) := by
    change L ((side ω b).1.1 + embed (-nearest x)) - N.point ω k = _
    rw [phase, map_neg, map_sub L, show L x = L (side ω b).1.1 - N.point ω k by
      unfold x
      rw [map_sub L, L.apply_symm_apply], map_add L, map_neg L]
    abel
  rw [he]
  have hp := (N.length_pos b).le
  have hw : 0 ≤ N.length b / N.k := div_nonneg hp (Nat.cast_nonneg _)
  change radius ((N.length b / N.k) • Grid.turn ω.1 (phase x)) ≤ _
  rw [Geometry.radius_smul hw, Grid.turn_radius]
  have hx := norm_offset_le (phase x)
  rw [offset, Set.indicator_of_mem (phase_mem x), id_eq] at hx
  have hd := div_le_self hp (by linarith [N.hk] : 1 ≤ (N.k : ℝ))
  have hr : radius (phase x) ≤ 2 :=
    (Scaling.Collision.Ring.radius_le_two_norm _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hr hw).trans (by linarith [N.covers b, N.width_four])

theorem patch_nonempty (ω : Sample) (k : Label) : (N.patch ω k).Nonempty := by
  obtain ⟨j,hj⟩ := N.nearby ω k (!k.1)
  refine ⟨(!k.1,j),N.mem_patch.mpr ⟨hj,Or.inl ?_⟩⟩
  exact Bool.not_ne_self _

def insertEquiv (ω : Sample) (k : Label) :
    Option ↥(N.patch ω k) ≃ ↥(insert k (N.patch ω k)) :=
  (Finset.subtypeInsertEquivOption (N.not_mem_patch ω k)).symm

theorem insertEquiv_none (ω : Sample) (k : Label) :
    (N.insertEquiv ω k none).val = k := rfl

theorem insertEquiv_some (ω : Sample) (k : Label) (j : ↥(N.patch ω k)) :
    (N.insertEquiv ω k (some j)).val = j.val := rfl

theorem patch_dimension (hc : N.Comparable) {S : Finset Label}
    (hs : S ⊆ insert k (N.patch ω k)) :
    Grid.dimension ↥S ≤ (capacity N.k * 5 ^ 3) * N.depth k.1 ^ 3 := by
  have h := N.larger.channels hc (hs.trans (N.patch_subset ω k))
  rw [N.larger_depth] at h
  exact h.trans_eq (by change capacity N.k * (5 * N.depth k.1) ^ 3 = _; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
