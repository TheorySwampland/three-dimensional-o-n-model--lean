module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Shell

/-! Physical coordinates for the ordinary graph and the graph with
a contracted exterior endpoint. A collapsed vertex is placed at the
center of its own block, outside the region of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Arrival
open Ring.Patch (oneRoot)

variable {s N : ℕ} {β : ℝ}

def offset (s N : ℕ) (i : ↥(box N)) := i.val - Wire.center s

def mergedPos (s N : ℕ) (i : Option ↥(box N)) : Site := i.elim (Wire.center s) Subtype.val

def mergedGraph (hb : 0 ≤ β) (s N : ℕ) :=
  Ring.identify (freeGraph hb (box N)) (Wire.right s N)

def sample (N : ℕ) : Site → Option ↥(box N) := some ∘ place N 0

theorem center_norm (s : ℕ) : ‖Wire.center s‖ = 40*(s:ℝ) := by
  rw [Wire.center, Pi.norm_single, Int.norm_natCast]
  push_cast
  rfl

theorem far_right (hs : 1 ≤ s) {v : Site} (hv : v ∈ box (10*s)) :
    v - Wire.center s ∉ box (3*s) := by
  intro h
  have hx := mem_box_norm.mp hv
  have hy := mem_box_norm.mp h
  have hd := norm_le_norm_sub_add (Wire.center s) v
  rw [center_norm,norm_sub_rev] at hd
  push_cast at hx hy
  linarith only [hx, hy, hd, show 0 < (s:ℝ) from Nat.cast_pos.mpr hs]

theorem right_some (hs : 1 ≤ s) {i : ↥(box N)} (hi : i.val ∈ box (10*s)) :
    Wire.right s N i = some i := by
  rw [Wire.right,ite_eq_right]
  exact fun h => far_right hs hi (Cut.box_subset (show s ≤ 3*s by omega) h)

theorem ordinary_local (hb : 0 ≤ β) (hs : 1 ≤ s) {x : ↥(box N)}
    (hx : x.val ∈ box (10*s)) :
    Local (freeGraph hb (box N)) (offset s N) x (right s N) s where
  inner _ hi := mem_right.mp hi
  outer := far_right hs hx
  step i j h _ := by
    rw [offset,offset,sub_sub_sub_cancel_right]
    exact Linear.step_norm h

theorem merged_step (hs : 1 ≤ s) {i j : ↥(box N)} (hij : ‖i.val-j.val‖ = 1)
    (hj : mergedPos s N (Wire.right s N j) ∈ box (2*s)) :
    ‖mergedPos s N (Wire.right s N i) - mergedPos s N (Wire.right s N j)‖ = 1 := by
  have hu := mem_box_norm.mp hj
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  push_cast at hu
  have hv : Wire.right s N j = some j := by
    unfold Wire.right
    split
    · rename_i h
      rw [Wire.right,ite_eq_left h] at hu
      change ‖Wire.center s‖ ≤ _ at hu
      rw [center_norm] at hu
      linarith
    · rfl
  rw [hv] at hu ⊢
  change ‖j.val‖ ≤ _ at hu
  have hi : i.val ∈ box (10*s) := by
    rw [mem_box_norm]
    push_cast
    linarith only [norm_le_norm_sub_add i.val j.val,hij,hs',hu]
  rw [right_some hs hi]
  exact hij

theorem merged_local (hb : 0 ≤ β) (hs : 1 ≤ s) (N : ℕ) :
    Local (mergedGraph hb s N) (mergedPos s N) none ((left s N).image some) s where
  inner i hi := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact mem_left.mp hj
  outer := by
    change Wire.center s ∉ box (3*s)
    rw [mem_box_norm,center_norm]
    push_cast
    linarith only [show 0 < (s:ℝ) from Nat.cast_pos.mpr hs]
  step i j h hj := by
    obtain ⟨⟨e,d⟩,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split at he
    · rename_i hd
      obtain ⟨rfl,rfl⟩ := hd
      let g := freeGraph hb (box N)
      have hu : ‖(g.left e).val - (g.right e).val‖ = 1 := by
        change ‖e.val.1 - (e.val.1 + Pi.single e.val.2 1)‖ = 1
        rw [norm_sub_rev, add_sub_cancel_left, Pi.norm_single,norm_one]
      cases d
      · exact merged_step hs hu hj
      · exact merged_step hs ((norm_sub_rev _ _).trans hu) hj
    · exact (he rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
