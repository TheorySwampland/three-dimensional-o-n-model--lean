module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Geometry.Definition

/-! Translating a local reading by a center inside the belt puts it in
every late inner box. A center outside the belt misses every early
far box, regardless of the outer cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Critical (mem_box_norm)

theorem early_card (d : ℕ) : d < (early d).card := by
  simp [early]

theorem late_card (d : ℕ) : d < (late d).card := by
  simp [late]

variable {r d n : ℕ} {i : Fin (slots d+1)} {x : Site}

private theorem early_bound (hi : i ∈ early d) : i.val ≤ d := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
  change 0 + a.val ≤ d
  omega

private theorem late_bound (hi : i ∈ late d) : d+1 ≤ i.val ∧ i.val ≤ 2*d+1 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
  change d+1 ≤ d+1 + a.val ∧ d+1 + a.val ≤ 2*d+1
  omega

theorem early_ok (hi : i ∈ early d) : Early i := by
  have h := early_bound hi
  unfold Early slots
  omega

theorem late_ok (hi : i ∈ late d) : Early i := by
  have h := late_bound hi
  unfold Early slots
  omega

theorem belt_subset (r d : ℕ) {n j : ℕ} (hn : n ≤ j) :
    belt r d n ⊆ box (combine j r) := by
  have h : (6*(d+1)+2)*Geometry.scale (slots d) n ≤ n := by
    apply le_trans _ (Nat.mul_div_le n (8*(slots d+1)+8))
    apply Nat.mul_le_mul_right
    unfold slots
    omega
  intro y hy
  apply mem_box_norm.mpr
  exact (mem_box_norm.mp hy).trans
    (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h.trans hn)) _))

private theorem margin (r : ℕ) {a b c : ℕ} (h : a+1 ≤ b) :
    (combine (a*c) r : ℝ) + c ≤ combine (b*c) r := by
  have hw := Nat.le_mul_of_pos_right c (width_pos r)
  have h' := Nat.mul_le_mul_right (width r) (Nat.mul_le_mul_right c h)
  rw [Nat.succ_mul, Nat.add_mul] at h'
  have hs : combine (a*c) r + c ≤ combine (b*c) r := by
    unfold combine
    omega
  exact_mod_cast hs

theorem near (hi : i ∈ late d) (hx : x ∈ belt r d n) :
    move x (box (Geometry.scale (slots d) n)) ⊆ innerBox r i n := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box _
  have hb := late_bound hi
  apply mem_box_norm.mpr
  refine (norm_add_le ..).trans ((add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hz)).trans ?_)
  exact margin r (a := 6*(d+1)+2) (b := 6*i.val+4) (by omega)

theorem far (hi : i ∈ early d) (hx : x ∉ belt r d n) :
    ∃ N, move x (box (Geometry.scale (slots d) n)) ⊆
      box N \ box (combine (Geometry.far i n) r) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  refine ⟨N + Geometry.scale (slots d) n, ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box _ \ box _
  refine Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr ?_,fun hy' => hx ?_⟩
  · rw [Nat.cast_add]
    exact (norm_add_le ..).trans (add_le_add hN (mem_box_norm.mp hz))
  have hb := early_bound hi
  apply mem_box_norm.mpr
  rw [← add_sub_cancel_right x z]
  refine (norm_sub_le ..).trans ((add_le_add (mem_box_norm.mp hy') (mem_box_norm.mp hz)).trans ?_)
  exact margin r (a := 6*i.val+5) (b := 6*(d+1)+2) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
