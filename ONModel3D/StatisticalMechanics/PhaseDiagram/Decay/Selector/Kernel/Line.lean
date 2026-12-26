module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Axis

/-! Translation and cubic symmetry transfer the estimate for a centered pair to
every displacement on a coordinate axis. The rounding of translated points changes
the limiting word by zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Tensor (point)
open Chain (mean_bare)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {p q : Space} {a : Fin 3} {m : ℝ}

/-- The position when the reflecting plane is translated to height zero. -/
def shifted (a : Fin 3) (m : ℝ) (p : Space) : Space := EuclideanSpace.single 0 (p a - m)

def shiftedSite (a : Fin 3) (m : ℝ) (p : Space) (R : ℕ) : Site :=
  Pi.single 0 (Tensor.corner R p a - ⌊R * m⌋)

theorem shifted_near (a : Fin 3) (m : ℝ) (p : Space) {R : ℕ} (hR : 0 < R) :
    ‖point R (shiftedSite a m p R) - shifted a m p‖ ≤ 2 / R := by
  let n := Tensor.corner R p a - ⌊R * m⌋
  have h1 : point R (shiftedSite a m p R) - shifted a m p =
      EuclideanSpace.single 0 ((n : ℝ) / R - (p a - m)) := by
    ext l
    by_cases hl : l = 0
    · subst l
      simp [shiftedSite, shifted, Tensor.point_apply, n]
    · simp [shiftedSite, shifted, Tensor.point_apply, hl]
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [h1, PiLp.norm_single, Real.norm_eq_abs, div_sub' hr.ne', abs_div, abs_of_pos hr,
    div_le_div_iff_of_pos_right hr, abs_le]
  have h2 := abs_le.mp (corner_error R p a)
  unfold n
  rw [Int.cast_sub]
  constructor <;> linarith [Int.floor_le ((R : ℝ) * m), Int.lt_floor_add_one ((R : ℝ) * m)]

theorem shifted_norm (m : ℝ) (hpq : ∀ l, l ≠ a → p l = q l) :
    ‖shifted a m p - shifted a m q‖ = ‖p - q‖ := by
  have h1 : shifted a m p - shifted a m q = EuclideanSpace.single 0 (p a - q a) := by
    ext l
    by_cases hl : l = 0
    · subst l
      simp [shifted]
    · simp [shifted, hl]
  have h2 : p - q = EuclideanSpace.single a (p a - q a) := by
    ext l
    by_cases hl : l = a
    · subst l
      simp
    · simp [hl, hpq l hl]
  rw [h1, h2, PiLp.norm_single, PiLp.norm_single]

theorem shifted_mean (h : Threshold.BoundaryState β ν) (i j : Fin N) (m : ℝ)
    (hpq : ∀ l, l ≠ a → p l = q l) (R : ℕ) :
    Chain.mean i j ν R [.pole true (shiftedSite a m p R), .pole false (shiftedSite a m q R)] =
      Chain.read i j ν [.pole true p, .pole false q] R := by
  let n := Tensor.corner R q a - Tensor.corner R p a
  have h1 : shiftedSite a m q R - shiftedSite a m p R = Pi.single 0 n := by
    funext l
    by_cases hl : l = 0
    · subst l
      simp [shiftedSite, n]
    · simp [shiftedSite, hl]
  have h2 : Tensor.corner R q - Tensor.corner R p = Pi.single a n := by
    funext l
    by_cases hl : l = a
    · subst l
      simp [n]
    · simp [Tensor.corner, hl, hpq l hl]
  simp only [Chain.read, List.map_cons, List.map_nil, Chain.Piece.atom, mean_bare,
    Growth.table_double h.stationary, h1, h2, Growth.charge_single h]

theorem line_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (ht : Generated h i j)
    (hpq : ∀ l, l ≠ a → p l = q l) (hp : p a < q a) :
    Tendsto (excess i j ν p q) atTop (𝓝 0) := by
  let b := (p a + q a) / 2
  let u := shifted a b p
  let v := shifted a b q
  have hu : u 0 < 0 := by simp [u, shifted, b]; linarith
  have hv : turn u = v := by
    ext l
    by_cases hl : l = 0
    · subst l
      simp [turn, u, v, shifted, b]
      ring
    · simp [turn, u, v, shifted, hl]
  have hm := center_limit h hij hf hh ht hu
  rw [hv] at hm
  have he : Tendsto (fun R => excess i j ν p q R - excess i j ν u v R) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h1 : ∀ l, l ≠ 0 → u l = v l := fun l hl => by simp [u, v, shifted, hl]
    have h2 : u 0 ≠ v 0 := by simp [u, v, shifted]; exact hp.ne
    obtain ⟨ρ, hρ, hh⟩ := axial_continuity h hij hf h1 h2 (half_pos hε)
    filter_upwards [hh, eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat 2).eventually (ge_mem_nhds hρ)] with R hR hr hd
    have h3 := hR _ _ ((shifted_near a b p hr).trans hd) ((shifted_near a b q hr).trans hd)
    rw [shifted_mean h i j b hpq] at h3
    rw [Real.dist_eq, sub_zero, excess, excess, show ‖u - v‖ = ‖p - q‖ from shifted_norm b hpq,
      sub_sub_sub_cancel_right]
    exact h3.trans_lt (half_lt_self hε)
  simpa only [zero_add, sub_add_cancel] using he.add hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
