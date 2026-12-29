module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole

/-! A terminal letter only reads the leaves whose balanced digits
all lie in the original one-step cell. A zero at any ancestor omits
the whole corresponding subtree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Finset Meet Reference StatisticalMechanics
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (extent combine grid child width_extent)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open UniqueCFT.Report (Law)
open Letter.Packet.Field (power_constant)
open scoped Classical

private theorem ancestor_center {m t : ℕ} {x : Site} (hx : x ∈ box (radius m t)) :
    ancestor m t x = 0 := by
  rw [ancestor_index]
  apply Block.mem_tile.mp
  rw [Block.tile,Block.center,smul_zero,add_zero,Block.mem_move_box,sub_zero]
  exact mem_box_norm.mp hx

private theorem digit_top {m t : ℕ} (i : ↥(box m)) (j : ↥(box (extent m t))) :
    digit m (t+1) (child (extent m t) i.val j) = i.val := by
  have hj : ancestor m (t+1) j.val = 0 := ancestor_center (by
    rw [radius_extent]
    exact j.property)
  have hi : ancestor m 1 i.val = 0 := ancestor_center (by
    rw [show (1:ℕ) = 0+1 by rfl,radius_extent,extent]
    exact i.property)
  have ha : ancestor m (t+1) (child (extent m t) i.val j) = i.val := by
    rw [child,width_extent,add_comm ((width m)^(t+1) • i.val) j.val,ancestor_shift,hj,zero_add]
  change (Tree.offset m (ancestor m (t+1) (child (extent m t) i.val j))).val = i.val
  rw [ha]
  change digit m 0 i.val = i.val
  rw [digit_eq_sub,ancestor_zero,hi,smul_zero,sub_zero]

private theorem digit_lower {m t l : ℕ} (hl : l < t+1)
    (i : ↥(box m)) (j : ↥(box (extent m t))) :
    digit m l (child (extent m t) i.val j) = digit m l j.val := by
  rw [child,width_extent,add_comm,digit_shift hl]

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}

theorem power_supported (hc : Mixing.Interior K) (t : ℕ) (i : Site) (w z : Word A (extent m t))
    (h : ∀ j, (∀ l < t+1, digit m l j.val ∈ K.cell) → w j = z j) :
    Tree.power (Terminal.rule hc) t i w = Tree.power (Terminal.rule hc) t i z := by
  induction t generalizing i with
  | zero =>
    change K.rule (w ∘ Terminal.cell hc) = K.rule (z ∘ Terminal.cell hc)
    apply congrArg K.rule
    funext d
    refine h _ fun l hl => ?_
    have he : l = 0 := by omega
    subst l
    have hindex : ancestor m 1 d.val = 0 := ancestor_center
      (by rw [show (1:ℕ) = 0+1 by rfl,radius_extent,extent]; exact (Terminal.cell hc d).property)
    change digit m 0 d.val ∈ K.cell
    rw [digit_eq_sub,ancestor_zero,zero_add,hindex,smul_zero,sub_zero]
    exact d.property
  | succ t ih =>
    let value (u : Word A (combine m (extent m t))) (d : ↥(box m)) :=
      Tree.power (Terminal.rule hc) t (child m i d) (Tree.group A m (extent m t) u d)
    have hbind (u : Word A (combine m (extent m t))) :
        Tree.power (Terminal.rule hc) (t+1) i u =
          (Law.array (value u ∘ Terminal.cell hc)).bind K.rule :=
      Letter.Packet.Sensor.restrict (value u) (Terminal.cell hc) (fun _ _ he => Subtype.ext
        (congrArg (fun d : ↥(box m) => d.val) he)) K.rule
    rw [hbind w,hbind z]
    apply congrArg (fun f => (Law.array f).bind K.rule)
    funext d
    apply ih
    intro j hj
    refine h (grid m _ (Terminal.cell hc d,j)) fun l hl => ?_
    change digit m l (child (extent m t) (Terminal.cell hc d).val j) ∈ K.cell
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt|rfl
    · rw [digit_lower hlt (Terminal.cell hc d) j]
      exact hj l hlt
    · rw [digit_top (Terminal.cell hc d) j]
      exact d.property

theorem compressed_digits [Nonempty A] (hc : Mixing.Interior K) (t : ℕ) :
    ∃ J : Channel (width (extent m t)) A, ∃ hi : Mixing.Interior J,
      (∀ i ∈ J.cell, ∀ l < t+1, digit m l i ∈ K.cell) ∧
        Terminal.rule hi = Tree.power (Terminal.rule hc) t := by
  let r := extent m t
  let S := (box r).filter (fun i => ∀ l < t+1, digit m l i ∈ K.cell)
  let back (w : ↥S → A) (x : ↥(box r)) :=
    if hx : x.val ∈ S then w ⟨x.val,hx⟩ else Classical.arbitrary A
  let J : Channel (width r) A :=
    ⟨S,fun w => Tree.power (Terminal.rule hc) t 0 (back w)⟩
  have hi : Mixing.Interior J := by
    intro i hi l
    have hf := (mem_filter.mp hi).1
    rw [PhaseDiagram.Pressure.box_mem_iff] at hf
    have hb : |i l| ≤ (r:ℤ) := abs_le.mpr (hf l)
    unfold width
    push_cast
    omega
  refine ⟨J,hi,fun i hi => (mem_filter.mp hi).2,?_⟩
  funext i w
  refine Eq.trans ?_ (power_constant hc t 0 i w)
  apply power_supported hc
  intro d hd
  have hb : d.val ∈ S := mem_filter.mpr ⟨d.property,hd⟩
  simp only [back,dite_eq_left hb,Function.comp_apply]
  rfl

theorem support_digits {t : ℕ} {J : Channel (width (extent m t)) A}
    (hJ : ∀ i ∈ J.cell, ∀ l < t+1, digit m l i ∈ K.cell)
    {T : Finset Site} {x : Site} (hx : x ∈ J.support T) {l : ℕ} (hl : l < t+1) :
    digit m l x ∈ K.cell := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  rw [width_extent,add_comm,digit_shift hl]
  exact hJ j hj l hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
