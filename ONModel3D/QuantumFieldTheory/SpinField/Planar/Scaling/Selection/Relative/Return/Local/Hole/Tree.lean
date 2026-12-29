module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree

import Mathlib.Tactic.Linarith

/-! Omitting the center at the top step removes the entire central
child from the terminal private rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Hole

open Critical Reference Meet Finset
open Recovery.Layer.Band.Tree (extent combine grid child width_extent)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {m r : ℕ} {K : Channel (width m) A} {a : ℝ}

theorem width_clearance {i j : Site} (hi : i ≠ 0) (hj : j ∈ box r) :
    (width r : ℝ)/2 ≤ ‖width r • i + j‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  change i k ≠ 0 at hk
  have hk' : (1:ℤ) ≤ |i k| := by
    rcases lt_or_gt_of_ne hk with hk|hk
    · rw [abs_of_neg hk]; omega
    · rw [abs_of_pos hk]; omega
  have hk₁ : (1:ℝ) ≤ |(i k:ℝ)| := by exact_mod_cast hk'
  have hw (x : Site) : |(x k:ℝ)| ≤ ‖x‖ := by
    simpa only [Int.norm_eq_abs] using (norm_le_pi_norm x k)
  have hsmall := (hw j).trans (mem_box_norm.mp hj)
  have hprod : (width r:ℝ) ≤ |(width r:ℝ)*(i k:ℝ)| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hk₁
  have hsum := abs_sub ((width r:ℝ)*(i k:ℝ)+(j k:ℝ)) (j k:ℝ)
  rw [add_sub_cancel_right] at hsum
  have hval : (((width r • i + j) k : ℤ):ℝ) = (width r:ℝ)*(i k:ℝ)+(j k:ℝ) := by
    rw [Pi.add_apply,Int.cast_add,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  have hbig := hw (width r • i+j)
  rw [hval] at hbig
  have hr : (width r:ℝ) = 2*(r:ℝ)+1 := by simp [width]
  linarith only [hprod,hsum,hsmall,hbig,hr]

omit [Nonempty A] in

theorem power_hole (hc : Mixing.Interior K) (hzero : (0:Site) ∉ K.cell)
    (k : ℕ) (i : Site) (w z : Word A (extent m k))
    (hw : ∀ j, (width m:ℝ)^k/2 ≤ ‖j.val‖ → w j = z j) :
    Recovery.Layer.Band.Tree.power (Terminal.rule hc) k i w =
      Recovery.Layer.Band.Tree.power (Terminal.rule hc) k i z := by
  cases k with
  | zero =>
    change K.rule (w ∘ Terminal.cell hc) = K.rule (z ∘ Terminal.cell hc)
    apply congrArg K.rule
    funext j
    refine hw _ ?_
    have hne : j.val ≠ 0 := fun h => hzero (h ▸ j.property)
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    change j.val k ≠ 0 at hk
    have h₁ : (1:ℤ) ≤ |j.val k| := by
      rcases lt_or_gt_of_ne hk with hk|hk
      · rw [abs_of_neg hk]; omega
      · rw [abs_of_pos hk]; omega
    have h₂ : (1:ℝ) ≤ ‖j.val‖ := by
      refine (show (1:ℝ) ≤ |(j.val k:ℝ)| by exact_mod_cast h₁).trans ?_
      simpa only [Int.norm_eq_abs] using norm_le_pi_norm j.val k
    rw [pow_zero]
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans h₂
  | succ k =>
    let v (w : Word A (combine m (extent m k))) (d : ↥(box m)) :=
      Recovery.Layer.Band.Tree.power (Terminal.rule hc) k (child m i d)
        (Recovery.Layer.Band.Tree.group A m (extent m k) w d)
    have hbind (u : Word A (combine m (extent m k))) :
        Recovery.Layer.Band.Tree.power (Terminal.rule hc) (k+1) i u =
          (Law.array (v u ∘ Terminal.cell hc)).bind K.rule :=
      Sensor.restrict (v u) (Terminal.cell hc) (fun _ _ he => Subtype.ext
        (congrArg (fun d : ↥(box m) => d.val) he)) K.rule
    rw [hbind w,hbind z]
    apply congrArg (fun f => (Law.array f).bind K.rule)
    funext d
    apply congrArg (Recovery.Layer.Band.Tree.power (Terminal.rule hc) k (child m i (Terminal.cell hc d)))
    funext j
    refine hw (grid m _ (Terminal.cell hc d,j)) ?_
    have hne : d.val ≠ 0 := fun h => hzero (h ▸ d.property)
    have h := width_clearance (r := extent m k) hne j.property
    change (width m:ℝ)^(k+1)/2 ≤ ‖width (extent m k) • d.val+j.val‖
    simpa only [width_extent,Nat.cast_pow] using h

private theorem power_support (hc : Mixing.Interior K) (hm : Margin K a)
    (hzero : (0:Site) ∉ K.cell) (k : ℕ) (i : Site) (w z : Word A (extent m k))
    (h : ∀ j, ‖j.val‖+1/2 ≤ (width (extent m k):ℝ)*a →
      (width m:ℝ)^k/2 ≤ ‖j.val‖ → w j = z j) :
    Recovery.Layer.Band.Tree.power (Terminal.rule hc) k i w =
      Recovery.Layer.Band.Tree.power (Terminal.rule hc) k i z := by
  let u (j : ↥(box (extent m k))) :=
    if ‖j.val‖+1/2 ≤ (width (extent m k):ℝ)*a then w j else z j
  refine (power_margin hc hm k i w u (fun j hj => (ite_eq_left hj).symm)).trans ?_
  refine power_hole hc hzero k i u z fun j hj => ?_
  by_cases hj' : ‖j.val‖+1/2 ≤ (width (extent m k):ℝ)*a
  · exact (ite_eq_left hj').trans (h j hj' hj)
  · exact ite_eq_right hj'

theorem compressed (hc : Mixing.Interior K) (hm : Margin K a) (hzero : (0:Site) ∉ K.cell)
    (k : ℕ) :
    let r := extent m k
    ∃ J : Channel (width r) A, ∃ hi : Mixing.Interior J,
      (∀ i ∈ J.cell, (width m:ℝ)^k/2 ≤ ‖i‖) ∧ Margin J a ∧
        Terminal.rule hi = Recovery.Layer.Band.Tree.power (Terminal.rule hc) k := by
  intro r
  let C := (box r).filter fun i => ‖i‖+1/2 ≤ (width r:ℝ)*a ∧ (width m:ℝ)^k/2 ≤ ‖i‖
  let back (w : ↥C → A) (x : ↥(box r)) :=
    if hx : x.val ∈ C then w ⟨x.val,hx⟩ else Classical.arbitrary A
  let J : Channel (width r) A :=
    ⟨C,fun w => Recovery.Layer.Band.Tree.power (Terminal.rule hc) k 0 (back w)⟩
  have hi : Mixing.Interior J := by
    intro i hi l
    have hf := (mem_filter.mp hi).1
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff] at hf
    have hu := hf l
    have hb : |i l| ≤ (r:ℤ) := abs_le.mpr hu
    unfold width
    push_cast
    omega
  have hs (i) (hi : i ∈ J.cell) : ‖i‖+1/2 ≤ (width r:ℝ)*a :=
    (mem_filter.mp hi).2.1
  refine ⟨J,hi,fun i hi => (mem_filter.mp hi).2.2,
    fun x y he => congrArg J.rule (funext fun d => he d (hs _ d.property)),?_⟩
  funext i w
  refine Eq.trans ?_ (power_constant hc k 0 i w)
  apply power_support hc hm hzero
  intro d h₁ h₂
  have hb : d.val ∈ C := mem_filter.mpr ⟨d.property,h₁,h₂⟩
  simp only [back,dite_eq_left hb,Function.comp_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Hole
end
