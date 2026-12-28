module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Definition

/-! # The translated current windows form a partition of unity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

open Screen.Flow (p b p_zero p_one p_bounds)

variable {n k : ℤ}

def pair (r : ℕ) (n : ℤ) : Finset ℤ := {n / (r:ℤ), n / (r:ℤ) - 1}

def corners (r : ℕ) (x : Site) : Finset Site :=
  Fintype.piFinset (fun i => pair r (x i))

def tent (r : ℕ) (x j : Site) : ℝ :=
  ∏ a, b r (x a - (r:ℤ) * j a)

theorem b_nonneg (hr : 0 < r) (n : ℤ) : 0 ≤ b r n := by
  rw [b, sub_nonneg]
  by_cases h : n ≤ r
  · rw [p_zero r (by omega : n - r ≤ 0)]
    exact (p_bounds _ _).1
  · rw [p_one hr (by omega : (r:ℤ) ≤ n)]
    exact (p_bounds _ _).2

theorem b_range (hr : 0 < r) (h : b r n ≠ 0) : 0 < n ∧ n < 2 * (r:ℤ) := by
  constructor
  · by_contra! h'
    exact h (by rw [b, p_zero _ h', p_zero _ (by omega), sub_self])
  · by_contra! h'
    exact h (by rw [b, p_one hr (by omega), p_one hr (by omega), sub_self])

theorem pair_mem (hr : 0 < r) (hb : b r (n - (r:ℤ)*k) ≠ 0) :
    k ∈ pair r n := by
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr
  obtain ⟨h₁, h₂⟩ := b_range hr hb
  have h₃ : k ≤ n / (r:ℤ) := (Int.le_ediv_iff_mul_le hr').mpr (by rw [mul_comm]; omega)
  have h₄ : n / (r:ℤ) < k + 2 :=
    (Int.ediv_lt_iff_lt_mul hr').mpr (by rw [add_mul, mul_comm k]; omega)
  rw [pair, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem pair_sum (hr : 0 < r) (n : ℤ) :
    ∑ k ∈ pair r n, b r (n - (r:ℤ)*k) = 1 := by
  have h := tile_interval hr n
  rw [pair, Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  set a := n / (r:ℤ)
  rw [b, b, mul_sub, mul_one, p_zero _ (by omega : n - (r:ℤ)*a-r ≤ 0),
    p_one hr (by omega : (r:ℤ) ≤ n - ((r:ℤ)*a-r))]
  rw [show n - ((r:ℤ) * a - r) - r = n - (r:ℤ) * a by ring]
  ring

theorem tent_nonneg (hr : 0 < r) (x j : Site) : 0 ≤ tent r x j :=
  Finset.prod_nonneg fun _ _ => b_nonneg hr _

theorem corners_sum (hr : 0 < r) (x : Site) : ∑ j ∈ corners r x, tent r x j = 1 := by
  have h := Finset.prod_univ_sum (fun i => pair r (x i))
    (fun i k => b r (x i - (r:ℤ)*k))
  exact h.symm.trans (Finset.prod_eq_one fun i _ => pair_sum hr _)

theorem corner_mem (hr : 0 < r) (h : tent r x j ≠ 0) : j ∈ corners r x := by
  refine Fintype.mem_piFinset.mpr fun a => pair_mem hr ?_
  exact fun hn => h (Finset.prod_eq_zero (Finset.mem_univ a) hn)

theorem center_apply (r : ℕ) (j : Site) (a : Fin 3) :
    center r j a = (r:ℤ) * j a := by
  rw [center, Pi.smul_apply, nsmul_eq_mul]

theorem tent_local (hr : 0 < r) (h : tent r x j ≠ 0) :
    dist x (center r j) ≤ ↑(2*r : ℕ) := by
  rw [← mem_move_box, Thin.mem_move_iff, box_mem_iff]
  intro a
  have h' := b_range (r := r) (n := x a - (r:ℤ)*j a) hr (fun hn =>
    h (Finset.prod_eq_zero (Finset.mem_univ a) hn))
  rw [Pi.sub_apply, center_apply]
  omega

theorem coeff_local (hr : 0 < r) {i : Fin 3} (h : Flow.coeff r i x ≠ 0) :
    x ∈ box (2*r) := by
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp h
  rw [box_mem_iff]
  intro a
  by_cases ha : a = i
  · subst a
    have hx : 0 ≤ x i := by
      by_contra! hx
      exact hi (by rw [p_zero _ (by omega), p_zero _ hx.le, sub_self])
    have hy : x i < (r:ℤ) := by
      by_contra! hy
      exact hi (by rw [p_one hr (by omega), p_one hr hy, sub_self])
    omega
  have hh := b_range (n := x a) hr (fun hn =>
    hj (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) hn))
  omega

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
