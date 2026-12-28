module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Face
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FinCases

/-! The total endpoint weight at all six faces of each
axis-aligned rectangle is at most a constant times the cube
volume, independently of the rectangle size or position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open StatisticalMechanics
open Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position
  (weight_nonneg rowSet mem_rowSet sum_weight_le)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {r : ℕ} {V : Finset Site} {c : Site}

theorem slab_card (hv : V ⊆ move c (box (2*r))) (i : Fin 3) (n : ℤ) :
    #{x ∈ V | x i = n} ≤ (4*r+1)^2 := by
  let U (j : Fin 3) : Finset ℤ :=
    if i = j then {n} else Icc (c j - 2*r) (c j + 2*r)
  have hs : {x ∈ V | x i = n} ⊆ Fintype.piFinset U := by
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have hb : x - c ∈ box (2*r) := (mem_move c _).mp (by simpa using hv hx)
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases he : i = j
    · subst j
      simp [U,hi]
    simp only [U,ite_eq_right he,mem_Icc]
    have ht := (box_mem_iff _ _).mp hb j
    rw [Pi.sub_apply] at ht
    omega
  refine (card_le_card hs).trans_eq ?_
  have hb (j : Fin 3) : #(Icc (c j - 2*(r:ℤ)) (c j + 2*r)) = 4*r+1 := by
    rw [Int.card_Icc]
    omega
  rw [Fintype.card_piFinset,Fin.prod_univ_three]
  fin_cases i <;> simp [U,hb,pow_two]

theorem site_count (hr : 1 ≤ r) (hv : V ⊆ move c (box (2*r))) :
    (V.card : ℝ) ≤ 125 * (r:ℝ)^3 := by
  have hn : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hc : V.card ≤ (2*(2*r)+1)^3 := by
    refine (card_le_card hv).trans_eq ?_
    rw [move,Finset.card_map,box_card]
  calc
    _ ≤ (2*(2*(r:ℝ))+1)^3 := by exact_mod_cast hc
    _ ≤ (5*(r:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _
    _ = _ := by ring

theorem face_sum (hr : 1 ≤ r) (hv : V ⊆ move c (box (2*r))) (i : Fin 3) (z : ℤ) :
    (∑ x ∈ V, face r x i z) ≤ 750 * (r:ℝ)^3 := by
  let B := rowSet (-(z:ℝ)) r
  let F (n : ℤ) := StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.weight (13/14) r ((n:ℝ) + -(z:ℝ))
  let W := V.filter (fun x => x i ∈ B)
  have hn : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hw : W ⊆ V := filter_subset ..
  have hf (x) (hx : x ∈ W) : x i ∈ B := (mem_filter.mp hx).2
  have he : (∑ x ∈ V, face r x i z) = ∑ x ∈ W, F (x i) := by
    apply Eq.symm
    exact sum_subset hw fun x hx h => by
      have hm : x i ∉ B := fun hi => h (mem_filter.mpr ⟨hx,hi⟩)
      exact ite_eq_right (mt mem_rowSet.mpr hm)
  have hb : (∑ n ∈ B, F n) ≤ 30 * (r:ℝ) := by
    refine (sum_weight_le (α := 13/14) (by norm_num) (by norm_num) hn (-(z:ℝ))).trans_eq ?_
    ring
  rw [he,← sum_fiberwise_of_maps_to' (g := fun x : Site => x i) hf F]
  calc
    _ ≤ ∑ n ∈ B, (5*(r:ℝ))^2 * F n := by
      refine sum_le_sum fun n _ => ?_
      have hc : (#{x ∈ W | x i = n} : ℝ) ≤ (5*(r:ℝ))^2 :=
        le_trans (b := (4*(r:ℝ)+1)^2) (by exact_mod_cast slab_card (hw.trans hv) i n)
          (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (weight_nonneg hn)
    _ = (5*(r:ℝ))^2 * ∑ n ∈ B, F n := (mul_sum ..).symm
    _ ≤ (5*(r:ℝ))^2 * (30*r) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by ring

theorem wall_sum (hr : 1 ≤ r) (hv : V ⊆ move c (box (2*r))) (e : Site × Site) :
    (∑ x ∈ V, wall r x e) ≤ 4500 * (r:ℝ)^3 := by
  unfold wall
  rw [sum_comm]
  refine le_trans (b := ∑ _i : Fin 3, (750 * (r:ℝ)^3 + 750 * (r:ℝ)^3)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [sum_add_distrib]
    exact add_le_add (face_sum hr hv _ _) (face_sum hr hv _ _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem root_sum (hr : 1 ≤ r) (hv : V ⊆ move c (box (2*r))) (K : Finset (Site × Site)) :
    (∑ x ∈ V, root r (K.biUnion rect) x ^ 13) ≤ (125 + 4500 * K.card) * (r:ℝ)^3 := by
  refine le_trans (sum_le_sum fun x _ => face_cover hr K x) ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul,mul_one,sum_comm]
  refine (add_le_add (site_count hr hv) (sum_le_sum fun e _ => wall_sum hr hv e)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
