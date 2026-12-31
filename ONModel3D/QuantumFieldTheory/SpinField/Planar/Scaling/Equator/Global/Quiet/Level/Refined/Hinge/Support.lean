module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three support circles suffice for the two arms and the central reference disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

open scoped Classical

private theorem support {a b : ℂ} {u v h : ℝ} (hu : u ∈ Icc (1/20) 1)
    (hv : v ∈ Icc (1/20) 1) (ha : ‖a‖ ∈ Icc (h^3) 1)
    (hb : ‖b‖ ∈ Icc (h^3) 1) (he : h^3 ≤ dist a b) :
    RimSet h (ball a u ∪ ball 0 v) (ball b u ∪ ball 0 v) (ball 0 v) := by
  let A := (a,u)
  let B := (b,u)
  let Z := ((0:ℂ),v)
  let K : Finset (ℂ × ℝ) := {A,B,Z}
  refine ⟨K,?_,?_,?_,?_⟩
  · exact (Finset.card_insert_le ..).trans (by
      have h₁ := Finset.card_insert_le B ({Z} : Finset (ℂ × ℝ))
      rw [Finset.card_singleton] at h₁
      omega)
  · have hw {x : ℂ} {r : ℝ} (h : (x,r) ∈ K) :
        frontier (ball x r) ⊆ ⋃ i ∈ K, sphere i.1 i.2 :=
      fun _ hz => mem_iUnion₂.mpr ⟨_,h,frontier_ball_subset_sphere hz⟩
    have hx := hw (show (a,u) ∈ K by simp [A,K])
    have hy := hw (show (b,u) ∈ K by simp [B,K])
    have hz := hw (show ((0:ℂ),v) ∈ K by simp [Z,K])
    exact union_subset (union_subset ((frontier_union_subset ..).trans (union_subset (inter_subset_left.trans hx) (inter_subset_right.trans hz)))
      ((frontier_union_subset ..).trans (union_subset (inter_subset_left.trans hy) (inter_subset_right.trans hz)))) hz

  · intro i hi
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨ha.2,hu⟩
    · exact ⟨hb.2,hu⟩
    exact ⟨by change ‖(0:ℂ)‖ ≤ 1; simp,hv⟩
  intro i hi j hj hij
  rw [Prod.dist_eq]
  refine le_max_of_le_left ?_
  simp only [K,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact (hij rfl).elim |
      simpa only [A,B,Z,dist_zero_right,dist_zero_left] using ha.1 |
      simpa only [A,B,Z,dist_zero_right,dist_zero_left] using hb.1 |
      exact he | exact he.trans_eq (dist_comm a b)

theorem rims {w : ℝ} (k : Data θ d r) (hw : w^3 ≤ d/5) :
    RimSet w (Bow.arm (θ,r) d π) (Bow.arm (θ,r) d 0) ((circle θ).disk r) := by
  rw [Bow.arm,Bow.arm,Chart.disk,circle_center,circle_radius,base_disk k.base k.radius,
    k.disk π,k.disk 0]
  have hn (u : ℝ) : ‖offset θ d r • Bow.Fan.unit u‖ ∈ Icc (w^3) 1 := by
    rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg k.offset_bounds.1.le]
    exact ⟨hw.trans k.gap.1,k.offset_bounds.2.trans (by norm_num)⟩
  have hb {u : ℝ} (h : u ∈ Icc (9/100) (1/3)) : u ∈ Icc (1/20) 1 :=
    ⟨(by norm_num : (1:ℝ)/20 ≤ 9/100).trans h.1,h.2.trans (by norm_num)⟩
  refine support (hb k.range) (hb (base_range k.base k.radius)) (hn π) (hn 0) ?_
  have he : Bow.Fan.unit π = -Bow.Fan.unit 0 := by
    apply Complex.ext <;> simp [Bow.Fan.unit]
  rw [he,smul_neg,dist_eq_norm,neg_sub_left,← two_smul ℝ,norm_neg,norm_smul]
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [(hn 0).1,norm_nonneg (offset θ d r • Bow.Fan.unit 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
