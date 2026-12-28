module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Pure

/-!
# Number of reports in the clipped superposition

Within a single color choose any point in the cutoff as an auxiliary
origin. Every other point of that color is then within twice the cutoff
width, or four times the original depth in its own units. This keeps
the bound independent of the volume of the underlying lattice box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets)

theorem cut_symm {ω : Sample} {i j : Label} (h : j ∈ N.cut ω i) : i ∈ N.cut ω j := by
  rw [mem_cut, ← neg_sub, Geometry.radius_neg]
  exact N.mem_cut.mp h

theorem depth_le (hc : N.Comparable) (b c : Bool) : N.depth b ≤ 2 * N.depth c := by
  have hw : 0 < N.width := by linarith [N.width_four]
  rw [depth, depth, ← mul_div_assoc, div_le_div_iff₀ (N.length_pos b) (N.length_pos c)]
  calc
    N.width * N.length c ≤ N.width * (2 * N.length b) :=
      mul_le_mul_of_nonneg_left (hc c b) hw.le
    _ = _ := by ring

private theorem two_point {ω : Sample} {i j l : Label}
    (hj : j ∈ N.cut ω i) (hl : l ∈ N.cut ω i) :
    radius (N.point ω l - N.point ω j) ≤ 200 * N.width := by
  have he (x : Point 2) : radius x = ‖WithLp.toLp 2 x‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  have h := N.mem_cut.mp hj
  have h' := N.mem_cut.mp hl
  rw [← sub_sub_sub_cancel_right _ _ (N.point ω i)]
  simp only [he, WithLp.toLp_sub] at h h' ⊢
  exact (norm_sub_le _ _).trans (by linarith)

private theorem fit {ω : Sample} {i j l : Label}
    (hc : N.Comparable) (hj : j ∈ N.cut ω i) (hl : l ∈ N.cut ω i) (he : l.1 = j.1) :
    l ∈ (Grid.Net.cells N.k (4 * N.depth i.1)).map (localTag j) := by
  have eq : localTag j (l.2 - j.2) = l :=
    Prod.ext he.symm (show j.2 + (l.2 - j.2) = l.2 by abel)
  refine Finset.mem_map.mpr ⟨_,?_,eq⟩
  rw [Grid.Net.radial (by linarith [N.hk] : 1 ≤ (N.k : ℝ))
    (by linarith [N.depth_one i.1] : 1 ≤ 4 * N.depth i.1) _ ω.1]
  have h := N.two_point hj hl
  rw [← eq, point_localTag, Geometry.radius_smul (N.length_pos j.1).le] at h
  have hd := N.depth_le hc j.1 i.1
  refine le_trans ?_ (show 200 * N.depth j.1 ≤ 100 * (4 * N.depth i.1) by linarith)
  rw [depth, ← mul_div_assoc, le_div_iff₀' (N.length_pos _)]
  exact h

private theorem card_color (hc : N.Comparable) (ω : Sample) (i : Label) (b : Bool) :
    ((N.cut ω i).filter fun j => j.1 = b).card ≤
      (Grid.Net.cells N.k (4 * N.depth i.1)).card := by
  rcases ((N.cut ω i).filter fun j => j.1 = b).eq_empty_or_nonempty with h | ⟨j,hj⟩
  · simp [h]
  obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
  rw [← Finset.card_map (localTag j)]
  refine Finset.card_le_card fun l hl => ?_
  obtain ⟨hl,hb'⟩ := Finset.mem_filter.mp hl
  exact N.fit hc hj hl (hb'.trans hb.symm)

def capacity (k : ℕ) : ℝ := 256 * Grid.Net.capacity k

theorem capacity_pos (k : ℕ) : 0 < capacity k :=
  mul_pos (by norm_num) (Grid.Net.capacity_pos _)

theorem channels (hc : N.Comparable) {ω : Sample} {i : Label} {S : Finset Label}
    (hs : S ⊆ N.cut ω i) :
    Grid.dimension ↥S ≤ capacity N.k * N.depth i.1 ^ 3 := by
  have hu : N.cut ω i ⊆ ((N.cut ω i).filter fun j => j.1 = false) ∪
      ((N.cut ω i).filter fun j => j.1 = true) := by
    intro j hj
    cases he : j.1 <;> simp [hj,he]
  have hcard := (Finset.card_le_card (hs.trans hu)).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (N.card_color hc ω i false) (N.card_color hc ω i true)))
  have he : (S.card : ℝ) ≤ 2 * (Grid.Net.cells N.k (4 * N.depth i.1)).card := by
    rw [two_mul]
    exact_mod_cast hcard
  have hb := Grid.Net.channels (by linarith [N.hk] : 1 ≤ (N.k : ℝ))
    (by linarith [N.depth_one i.1] : 1 ≤ 4 * N.depth i.1)
  simp only [Grid.dimension, Grid.Net.Index, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_ofNat, capacity] at hb ⊢
  linarith

theorem card_cut (hc : N.Comparable) (ω : Sample) (i : Label) :
    ((N.cut ω i).card : ℝ) ≤ capacity N.k * N.depth i.1 ^ 3 := by
  refine le_trans ?_ (N.channels hc (Finset.Subset.refl (N.cut ω i)))
  simp only [Grid.dimension, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) (N.cut ω i).card]

theorem marks_card (ω : Sample) (u : Site) (b : Bool) :
    ((N.labels ω u).filter fun i => i.1 = b).card ≤ 1 := by
  rw [N.select_labels, Finset.card_map]
  unfold single Frame.cellLabels
  dsimp only
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
