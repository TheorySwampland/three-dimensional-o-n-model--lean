module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! If a transferred support contains the output root, its
preimage must meet the corresponding neighborhood. This
localizes the cost on the input before summing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

variable {X Y V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

variable {f : Family X V} {g : Family Y W} {N : Y → Finset X} {L K : ℝ}

structure Move (f : Family X V) (g : Family Y W) (N : Y → Finset X) (L : ℝ) where
  fee : Finset Y → Finset X → ℝ
  nonneg : ∀ j i, 0 ≤ fee j i
  paid : ∀ i ∈ f.active, ∑ j ∈ g.active, fee j i ≤ L
  localize : ∀ j ∈ g.active, ∀ i ∈ f.active, fee j i ≠ 0 →
    ∀ y ∈ j, ∃ x ∈ i, x ∈ N y

namespace Move

variable (m : Move f g N L)

def Transfers (v : V) (w : W) : Prop :=
  ∀ j ∈ g.active, j.Nonempty → g.cost w j ≤ ∑ i ∈ f.active, m.fee j i * f.cost v i

theorem restrict {v : V} {w : W} (ht : m.Transfers v w)
    {j : Finset Y} (hj : j ∈ g.active) {y : Y} (hy : y ∈ j) :
    g.cost w j ≤ ∑ i ∈ f.block (N y), m.fee j i * f.cost v i := by
  refine (ht j hj ⟨y,hy⟩).trans_eq (sum_subset (filter_subset _ _) ?_).symm
  intro i hi he
  have hz : m.fee j i = 0 := by
    by_contra hn
    obtain ⟨x,hx,hxy⟩ := m.localize j hj i hi hn y hy
    exact he (mem_filter.mpr ⟨hi,x,hxy,hx⟩)
  rw [hz,zero_mul]

theorem control {v : V} {w : W} (ht : m.Transfers v w) (hl : 0 ≤ L)
    (hk : 0 ≤ K) (hn : ∀ y, ((N y).card:ℝ) ≤ K) :
    ‖w‖ ≤ L*K*‖v‖ := by
  refine g.bound w _ (by positivity) fun y => ?_
  refine (sum_le_sum (fun j hj => m.restrict ht (mem_filter.mp hj).1
    (mem_filter.mp hj).2)).trans ?_
  rw [sum_comm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((f.budget (N y) v).trans
    (mul_le_mul_of_nonneg_right (hn y) (norm_nonneg _))) hl)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (f.nonneg v i)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => m.nonneg j i)).trans
    (m.paid i (mem_filter.mp hi).1)

def doubled : Move f g N (2*L) where
  fee j i := 2*m.fee j i
  nonneg j i := mul_nonneg two_pos.le (m.nonneg j i)
  paid i hi := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (m.paid i hi) two_pos.le
  localize j hj i hi he := m.localize j hj i hi (right_ne_zero_of_mul he)

theorem weighted [NormedSpace ℝ V] [NormedSpace ℝ W]
    {P : V ≃L[ℝ] V} {R : W ≃L[ℝ] W} {r : X → ℝ} {s : Y → ℝ}
    (hp : f.Weights P r) (hr : g.Weights R s) (he : ∀ y, ∀ x ∈ N y, s y - r x ≤ log 2)
    {v : V} {w : W} (ht : m.Transfers v w) : m.doubled.Transfers (P v) (R w) := by
  intro j hj hne
  rw [hr w j hj]
  refine (mul_le_mul_of_nonneg_left (ht j hj hne) (exp_pos _).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  change _ ≤ 2*m.fee j i * f.cost (P v) i
  rw [hp v i hi]
  by_cases h : m.fee j i = 0
  · simp only [h,zero_mul,mul_zero,le_refl]
  have hx : exp (height s j) ≤ 2 * exp (height r i) := by
    refine height_le r s hne fun y hy => ?_
    obtain ⟨x,hi',hn⟩ := m.localize j hj i hi h y hy
    exact ⟨x,hi',he y x hn⟩
  exact (mul_le_mul_of_nonneg_right hx (mul_nonneg (m.nonneg j i) (f.nonneg v i))).trans_eq
    (by ring)

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
