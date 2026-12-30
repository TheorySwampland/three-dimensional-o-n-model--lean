module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the minimum of the two reference masses on each
ring. Reports without enough such mass are paid for by records
failing the reference test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X]

/-- Weight of a fiber of the observed report. -/
def marginal (r : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x with r x = y, p x

/-- The common mass on a set of reference records. -/
def common (p q : X → ℝ) (H : X → Prop) (x : X) : ℝ :=
  if H x then min (p x) (q x) else 0

/-- A report is poor if the common mass cannot pay for a
quarter of the larger of its two weights. -/
def poor (p q : X → ℝ) (r : X → Y) (H : X → Prop) : Set Y :=
  {y | 4 * marginal r (common p q H) y < max (marginal r p y) (marginal r q y)}

variable {p q : X → ℝ} {H : X → Prop} {r : X → Y}

omit [Fintype X] in
theorem common_swap (p q : X → ℝ) (H : X → Prop) : common p q H = common q p H := by
  funext x
  simp only [common, min_comm]

theorem poor_swap (p q : X → ℝ) (r : X → Y) (H : X → Prop) :
    poor p q r H = poor q p r H := by
  ext y
  simp only [poor, Set.mem_ofPred_eq]
  rw [common_swap, max_comm]

omit [Fintype X] in
theorem common_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x : X) :
    0 ≤ common p q H x := by
  unfold common
  split
  · exact le_min (hp x) (hq x)
  exact le_rfl

omit [Fintype X] in
theorem common_le (hq : ∀ x, 0 ≤ q x) (x : X) : common p q H x ≤ q x := by
  unfold common
  split
  · exact min_le_right _ _
  exact hq x

private theorem poor_fiber (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hh : ∀ x, H x → p x ≤ 2*q x ∧ q x ≤ 2*p x)
    {y : Y} (hy : y ∈ poor p q r H) :
    marginal r (fun x => p x + q x) y ≤
      4 * marginal r (fun x => if H x then 0 else p x + q x) y := by
  let m := marginal r (common p q H) y
  let b := marginal r (fun x => if H x then 0 else p x + q x) y
  have ht (u : X → ℝ) (hu : ∀ x, u x ≤ p x + q x)
      (hv : ∀ x, H x → u x ≤ 2 * min (p x) (q x)) :
      marginal r u y ≤ 2*m + b := by
    unfold m b marginal
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold common
    by_cases hx : H x
    · simpa only [ite_eq_left hx, add_zero] using hv x hx
    simpa only [ite_eq_right hx, mul_zero, zero_add] using hu x
  have hp' := ht p (fun x => le_add_of_nonneg_right (hq x)) fun x hx => by
    rcases le_total (p x) (q x) with he | he
    · rw [min_eq_left he]
      linarith only [hp x]
    rw [min_eq_right he]
    exact (hh x hx).1
  have hq' := ht q (fun x => le_add_of_nonneg_left (hp x)) fun x hx => by
    rcases le_total (p x) (q x) with he | he
    · rw [min_eq_left he]
      exact (hh x hx).2
    rw [min_eq_right he]
    linarith only [hq x]
  have he : marginal r (fun x => p x + q x) y = marginal r p y + marginal r q y :=
    sum_add_distrib
  have hm : 4*m < 2*m + b := lt_of_lt_of_le hy (max_le hp' hq')
  rw [he]
  change marginal r p y + marginal r q y ≤ 4*b
  linarith only [hm, hp', hq']

theorem poor_mass [Fintype Y] (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hh : ∀ x, H x → p x ≤ 2*q x ∧ q x ≤ 2*p x) (r : X → Y) :
    ∑ x with r x ∈ poor p q r H, (p x + q x) ≤ 4 * ∑ x with ¬ H x, (p x + q x) := by
  let O := poor p q r H
  let J := univ.filter (fun x => r x ∈ O)
  let T := univ.filter (· ∈ O)
  let m (x : X) := p x + q x
  let w (x : X) := if H x then 0 else p x + q x
  have hs : (∑ x ∈ J, m x) = ∑ y ∈ T, marginal r m y := by
    refine (sum_fiberwise_of_maps_to (s := J) (g := r) (t := T)
      (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) m).symm.trans ?_
    refine sum_congr rfl fun y hy => ?_
    unfold J marginal
    rw [filter_filter]
    refine sum_congr (filter_congr fun x _ => ⟨And.right, fun hx => ⟨?_, hx⟩⟩) fun _ _ => rfl
    rw [hx]
    exact (mem_filter.mp hy).2
  have ht : (∑ y, marginal r w y) = ∑ x with ¬ H x, (p x + q x) := by
    unfold marginal
    refine (sum_fiberwise_of_maps_to (s := univ) (g := r) (t := univ)
      (fun _ _ => mem_univ _) w).trans ?_
    simp only [w, sum_filter, ite_not]
  refine hs.trans_le ((sum_le_sum fun y hy => poor_fiber hp hq hh (mem_filter.mp hy).2).trans ?_)
  rw [← mul_sum, ← ht]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun y _ _ => sum_nonneg fun x _ => ?_) (by norm_num)
  split
  · exact le_rfl
  exact add_nonneg (hp x) (hq x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
