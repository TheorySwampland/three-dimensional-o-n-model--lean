module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Grid.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Super
import Mathlib.Tactic.Linarith

/-! Compare pressure increments on the two tori one window at a time,
then sum over a bounded cover of the original torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid

open Finset StatisticalMechanics PhaseDiagram
open Threshold (Side Cube project)

private theorem step_bound {K : ℝ} (hc : Comparisons K) (L : Side)
    {r : ℕ} (hr : 1 ≤ r) (h : 32*r ≤ L.val) (c : Cube L) (A : Finset (Cube L)) :
    8*(value (project L) (A ∪ patch (project L) c r) - value (project L) A) ≤
      value (project (twice L)) (pre L (A ∪ patch (project L) c r)) -
        value (project (twice L)) (pre L A) + 8*K := by
  let p := project L
  let q := project (twice L)
  let s := univ.filter fun d => drop L d = c
  let P := fun d => patch q d r
  obtain ⟨hdis,hpre,hchange⟩ := sheet L hr h c A
  have hlarge : 32*r ≤ (twice L).val := by
    change 32*r ≤ 2*L.val
    omega
  have hupper := (hc p c r A hr (chart L hr h)).2
  have hgain := gain_sum q (pre L A) s P hdis
  change pre L (A ∪ patch p c r) = pre L A ∪ s.biUnion P at hpre
  rw [← hpre] at hgain
  have hsum : 8*Pressure.change p c r A ≤
      value q (pre L (A ∪ patch p c r)) - value q (pre L A) := by
    calc
      8*Pressure.change p c r A = ∑ d ∈ s, Pressure.change p c r A := by
        rw [sum_const,show s.card = 8 from fiber_card L c,nsmul_eq_mul]
        rfl
      _ = ∑ d ∈ s, Pressure.change q d r (pre L A) :=
        sum_congr rfl fun d hd => (hchange d hd).symm
      _ ≤ ∑ d ∈ s, (value q (pre L A ∪ P d) - value q (pre L A)) :=
        sum_le_sum (fun d _ => (hc q d r (pre L A) hr (chart (twice L) hr hlarge)).1)
      _ ≤ _ := hgain
  change 8*(value p (A ∪ patch p c r)-value p A) ≤
    value q (pre L (A ∪ patch p c r))-value q (pre L A)+8*K
  linarith only [hupper, hsum]

private theorem cover_bound {K : ℝ} (hc : Comparisons K) (L : Side)
    {r : ℕ} (hr : 1 ≤ r) (h : 32*r ≤ L.val) (C : Finset (Cube L)) :
    let A := C.biUnion fun c => patch (project L) c r
    8*value (project L) A ≤ value (project (twice L)) (pre L A) + 8*(C.card:ℝ)*K := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [value,pre,partition_empty]
  | @insert c C hnot ih =>
    have hb := step_bound hc L hr h c (C.biUnion fun z => patch (project L) z r)
    dsimp only at ih ⊢
    rw [biUnion_insert,union_comm (patch (project L) c r),card_insert_of_notMem hnot,
      Nat.cast_add,Nat.cast_one]
    linarith only [ih,hb]

/-- Doubling the period multiplies the full pressure by at least eight,
up to the cost of the bounded cover. -/
theorem jump_bound {K : ℝ} (hK : 0 ≤ K) (hc : Comparisons K) (L : Side) (h : 32 ≤ L.val) :
    8*value (project L) univ ≤ value (project (twice L)) univ + 8*(64:ℝ)^3*K := by
  let r := L.val/32
  have hr : 1 ≤ r := Nat.div_pos h (by decide)
  have hrL : 32*r ≤ L.val := by
    simpa only [r,Nat.mul_comm 32] using Nat.div_mul_le_self L.val 32
  obtain ⟨C,hC,hcover⟩ := cover L h
  have hA : C.biUnion (fun c => patch (project L) c r) = univ := by
    ext x
    simp only [mem_univ,iff_true]
    obtain ⟨c,hc,a,ha,he⟩ := hcover x
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨a,ha,he⟩⟩
  have hpre : pre L univ = univ := by
    ext x
    simp
  have hj := cover_bound hc L hr hrL C
  dsimp only at hj
  rw [hA,hpre] at hj
  have hC' : (C.card:ℝ) ≤ (64:ℝ)^3 := by exact_mod_cast hC
  exact hj.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (by norm_num)) hK))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid
end
