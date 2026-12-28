module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free

/-! A nonzero bridge from outside the tenfold cube to an interior
label must cross a layer about that label. All small cubes based at
the crossing remain far enough from the label for a one-root test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {β : ℝ} {N L r t : ℕ} {z u : Site} {a b : ↥(box N)}
  {q : ↥(box N) → ℝ} {w : List ↥(box N)}

def cell (t r : ℕ) : Finset Site :=
  (box (3*t)).filter fun u => ‖u‖ + 3*r ≤ 3*t

def layer (z : Site) (b : ↥(box N)) (L t r : ℕ) : Finset Site :=
  (cell t r).filter fun u => ¬ cube (z+u) (L*r) b

theorem mem_cell : u ∈ cell t r ↔ ‖u‖ + 3*r ≤ 3*t := by
  rw [cell,Finset.mem_filter,mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
  exact and_iff_right_of_imp fun h => (le_add_of_nonneg_right (by positivity)).trans h

theorem triangle (x y z : Site) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem step_norm {x y : ↥(box N)} {hb : 0 ≤ β}
    (h : (freeGraph hb (box N)).jump x y ≠ 0) : ‖x.val-y.val‖ = 1 := by
  obtain ⟨k,hk|hk⟩ := freeGraph_jump _ _ h
  · rw [norm_sub_rev,hk,add_sub_cancel_left,Pi.norm_single,norm_one]
  · rw [hk,add_sub_cancel_left,Pi.norm_single,norm_one]

theorem crossing {hb : 0 ≤ β} (ha : ¬ cube z r a)
    (hw : ordinary (freeGraph hb (box N)) q a b w ≠ 0)
    (hh : ∃ x ∈ w, cube z r x) :
    ∃ y ∈ w, ‖y.val-z‖ ≤ r ∧ (r:ℝ)-1 < ‖y.val-z‖ := by
  obtain ⟨x,hx,hx'⟩ := hh
  obtain ⟨p,j,v,rfl,hj,hp,_⟩ :=
    (NonGaussian.Height.first_of_forall hx hx' (good := fun _ => True) (by simp)).split
  obtain ⟨k,hk,hjump⟩ := ordinary_last_step (show a ≠ j by rintro rfl; contradiction) hw
  have hc := lt_of_not_ge (mt mem_box_norm.mpr (hp k hk))
  have ht := triangle k.val j.val z
  rw [step_norm hjump] at ht
  exact ⟨j,by simp,mem_box_norm.mp hj,by linarith only [hc,ht]⟩

theorem layer_cover {hb : 0 ≤ β} (hr : 1 ≤ r) (ht : (L+8)*r ≤ t)
    (ha : ¬ cube z (10*t) a) (hb' : cube z (2*t) b)
    (hw : ordinary (freeGraph hb (box N)) q a b w ≠ 0) :
    ∃ y ∈ w, ∀ v ∈ box r, y.val-z-v ∈ layer z b L t r := by
  have ht' : ((L:ℝ)+8)*r ≤ t := by exact_mod_cast ht
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hy := mem_box_norm.mp hb'
  rw [Nat.cast_mul,Nat.cast_two] at hy
  have hf : ¬ cube b.val ((L+4)*r) a := by
    intro h
    apply ha
    have hn := mem_box_norm.mp h
    push_cast at hn
    rw [cube,mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hn,hy,ht',triangle a.val b.val z,Nat.cast_nonneg (α:=ℝ) r,
      Nat.cast_nonneg (α:=ℝ) t]
  have hh : ∃ x ∈ w, cube b.val ((L+4)*r) x :=
    ⟨b,List.mem_of_getLast? (ordinary_ends _ _ hw).2,by simp [cube,mem_box_norm]; positivity⟩
  obtain ⟨y,hy',hu,hl⟩ := crossing hf hw hh
  push_cast at hu hl
  refine ⟨y,hy',fun v hv => Finset.mem_filter.mpr ⟨mem_cell.mpr ?_,?_⟩⟩
  · linarith only [hu,ht',hy,triangle y.val b.val z,norm_sub_le (y.val-z) v,mem_box_norm.mp hv]
  · intro h
    have hn := mem_box_norm.mp h
    rw [show b.val - (z + (y.val-z-v)) = v - (y.val-b.val) by abel,
      norm_sub_rev,Nat.cast_mul] at hn
    linarith only [hl,hr',hn,norm_le_norm_sub_add (y.val-b.val) v,mem_box_norm.mp hv]

theorem target_cover (r : ℕ) (hh : ∃ x ∈ w, cube z t x) :
    ∃ y ∈ w, ∀ v ∈ box r, y.val-z-v ∈ box (t+r) := by
  obtain ⟨y,hy,h⟩ := hh
  refine ⟨y,hy,fun v hv => mem_box_norm.mpr ?_⟩
  rw [Nat.cast_add]
  exact (norm_sub_le _ _).trans (add_le_add (mem_box_norm.mp h) (mem_box_norm.mp hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
