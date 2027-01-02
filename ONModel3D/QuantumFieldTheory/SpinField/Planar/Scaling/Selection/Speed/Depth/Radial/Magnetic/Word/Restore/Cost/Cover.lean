module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price
import Mathlib.Tactic.Linarith

/-! Above the original radius, charge the original center. Below it, keep that insertion's own center and pay only the remaining small levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical
open Product (Spot bill)
open Network.Volume (diameter)

variable {I : Type} {T : Finset (ℕ × Site)} {c t : ℝ} {b : ℕ → ℝ}
    {p : I → Spot} {d : I → ℕ}

def request (p : I → Spot) (d : I → ℕ) (b : ℕ → ℝ) (c t : ℝ)
    (w : ℕ × Site) : Prop :=
  ∃ i, (p i).size t (d i) ≤ c*b w.1 ∧
    2*dist (axis (b w.1) w.2) (p i).x + 2*b w.1 ≤ c*b w.1

def shared (p : I → Spot) (b : ℕ → ℝ) (c : ℝ) (T : Finset (ℕ × Site)) :=
  T.filter fun w => Close (fun i => (p i).y) (fun i => (p i).R) c (b w.1) w.2

def inner (p : I → Spot) (d : I → ℕ) (b : ℕ → ℝ) (c t : ℝ)
    (T : Finset (ℕ × Site)) (i : I) :=
  T.filter fun w => b w.1 ≤ (p i).R ∧ (p i).size t (d i) ≤ c*b w.1 ∧
    2*dist (axis (b w.1) w.2) (p i).x + b w.1 ≤ c*b w.1

theorem original (v : Spot) : 8 * dist v.x v.y ≤ v.R := by
  rw [dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (Collision.norm_le_radius _) (by norm_num : (0:ℝ) ≤ 8)).trans
    v.near

theorem cover [Fintype I] (hb : ∀ j, 0 < b j) (hc : 1 ≤ c)
    (hn : ∀ w ∈ T, request p d b c t w) :
    T ⊆ shared p b c T ∪ univ.biUnion (inner p d b c t T) := by
  intro w hw
  obtain ⟨i,hi,hd⟩ := hn w hw
  rcases le_total (p i).R (b w.1) with h|h
  · refine mem_union_left _ (mem_filter.mpr ⟨hw,i,
      h.trans (le_mul_of_one_le_left (hb w.1).le hc),?_⟩)
    linarith only [hd,original (p i),h,hb w.1,
      dist_triangle (axis (b w.1) w.2) (p i).x (p i).y]
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_filter.mpr ⟨hw,h,hi,by linarith only [hd,hb w.1]⟩⟩)

theorem cover_card [Fintype I] (hb : ∀ j, 0 < b j) (hc : 1 ≤ c)
    (hn : ∀ w ∈ T, request p d b c t w) :
    T.card * credit c ≤ (shared p b c T).card * credit c +
      ∑ i, (inner p d b c t T i).card * credit c := by
  have h : T.card ≤ (shared p b c T).card + ∑ i, (inner p d b c t T i).card :=
    (card_le_card (cover hb hc hn)).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add,Nat.cast_sum] at hr
  rw [← sum_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right hr (credit_pos (zero_lt_one.trans_le hc)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
