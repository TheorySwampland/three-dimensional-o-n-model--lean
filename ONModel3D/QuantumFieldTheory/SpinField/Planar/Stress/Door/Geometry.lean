module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import Mathlib.Tactic.Linarith

/-! A uniform comparison for a bounded set separated from an arbitrary set.
A singleton estimate takes care of separation scales below one grid cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open Stiffness.Slab (kernel_row_le_one kernel_nonneg)
open NonGaussian.Threshold (betaChi_pos)

private theorem cross_le_sum {Ω : Finset Site} {a b : ↥Ω → ℝ} (ha : 0 ≤ a) :
    latticeCross Ω a b ≤ ∑ x, a x := by
  unfold latticeCross cross Susceptibility.Ray.T
  apply Finset.sum_le_sum
  intro x _
  simp only [mul_assoc, ← Finset.mul_sum]
  refine mul_le_of_le_one_right (ha x) ?_
  refine le_trans ?_ (kernel_row_le_one (N := 2) (i := 0) (j := 1) (u := start Ω)
    (v := stop Ω) (J := fun _ => betaChi) (h := a + b) (by decide) x)
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (ha y)) (kernel_nonneg (by decide) (fun _ => betaChi_pos.le) x y)

private theorem singleton_bound {Ω A B : Finset Site} (hd : Disjoint A B)
    {y : Site} (hy : ∀ x ∈ A, x - y ∈ box 0) :
    UniformCross Ω B A (6 * betaChi) := by
  intro t ht
  let S := Ω ∩ A
  have hS : S ⊆ Ω := Finset.inter_subset_left
  have hA : S ⊆ A := Finset.inter_subset_right
  have hk : S ⊆ {y} := by
    intro x hx
    have hn := Critical.mem_box_norm.mp (hy x (hA hx))
    exact Finset.mem_singleton.mpr (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hn)))
  have h := cross_le_pin hS (supported_nonneg Ω B ht.le) (supported_nonneg Ω A ht.le)
    (fun _ hx => ite_eq_right (Finset.disjoint_left.mp hd (hA hx)))
    (fun x hx => ite_eq_right fun ha => hx (Finset.mem_inter.mpr ⟨x.property,ha⟩))
  refine h.trans ((cross_le_sum (boundary_nonneg _ _)).trans ?_)
  have hi : (S.card : ℝ) ≤ 1 := by
    exact_mod_cast ((Finset.card_le_card hk).trans (Finset.card_singleton y).le)
  refine (Finset.sum_le_sum fun x _ => boundary_upper Ω S x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) betaChi_pos.le) hi

/-- Diameter of the first support in units of its distance to the second.
The second support need not have bounded diameter. -/
theorem uniform_separated (ht : Current.BoundedTwist) (d : ℝ) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ (p : Site) (A B : Finset Site),
      (∀ x ∈ A, ‖x - p‖ ≤ d * r) →
      (∀ x ∈ A, ∀ y ∈ B, r ≤ ‖x - y‖) →
      ∀ Ω, UniformCross Ω A B C := by
  obtain ⟨M, hM, hm⟩ := uniformCross_of_boundedTwist ht
  obtain ⟨k, hk⟩ := exists_nat_gt (10 * d)
  let P := (↑((2 * k + 1 : ℕ) ^ 3 : ℕ) : ℝ)
  have hm' : 0 < max M (6 * betaChi) := lt_max_of_lt_left hM
  refine ⟨P * max M (6 * betaChi), mul_pos (by unfold P; positivity) hm', ?_⟩
  intro r hr p A B hA hs Ω t ht'
  let m := ⌊r / 10⌋₊
  have hlo : 10 * (m : ℝ) ≤ r :=
    by linarith only [Nat.floor_le (by positivity : 0 ≤ r / 10)]
  have hhi : r ≤ 10 * ((m : ℝ) + 1) :=
    by linarith only [Nat.lt_floor_add_one (r / 10)]
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := hs x hx x hy
    rw [sub_self, norm_zero] at this
    exact hr.not_ge this
  have hbox (x : Site) (hx : x ∈ A) : x - p ∈ box (k * (m + 1)) := by
    rw [Critical.mem_box_norm]
    push_cast
    linarith only [hA x hx, mul_le_mul_of_nonneg_left hhi hd,
      mul_le_mul_of_nonneg_right hk.le (by positivity : 0 ≤ (m : ℝ) + 1)]
  rw [latticeCross_swap]
  by_cases ha : A.Nonempty
  · obtain ⟨U, y, hU, hy, hu, hb⟩ := exists_patch p ha hbox Ω B t ht'
    apply hb.trans
    refine mul_le_mul_of_nonneg_left ?_ (by unfold P; positivity : 0 ≤ P)
    by_cases h0 : m = 0
    · rw [h0] at hu
      exact (singleton_bound (Disjoint.mono_left hU hab) hu t ht').trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      rw [latticeCross_swap]
      refine hm m (Nat.one_le_iff_ne_zero.mpr h0) y Ω U B (fun x hx => ?_)
        (fun z hz => ?_) t ht'
      · linarith only [Critical.mem_box_norm.mp (hu x hx), Nat.cast_nonneg (α := ℝ) m]
      · rw [norm_sub_rev]
        exact hlo.trans (hs _ (hU hy) _ hz)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simpa [latticeCross, cross, supported] using
      (mul_nonneg (by unfold P; positivity : 0 ≤ P) hm'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
