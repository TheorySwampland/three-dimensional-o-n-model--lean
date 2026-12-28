module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cover
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enlarge the finite union of slow intervals and marked points in
the physical transverse coordinate. A point counts as a degenerate
interval. Each period contributes at most eight intervals per side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse.Short Set MeasureTheory Metric

structure Marks (L T ε : ℝ) where
  n : ℕ
  left : Fin n → ℝ
  right : Fin n → ℝ
  order : ∀ i, left i ≤ right i
  count : (n : ℝ) ≤ 8 * (L / T)
  length : ∑ i, (right i - left i) ≤ ε * L
  cover : ∀ x ∈ Icc 0 L, ∃ i, ∃ y ∈ Icc (left i) (right i), |x - y| ≤ T

namespace Marks

variable {L T ε D x B : ℝ} (r : Marks L T ε)

def spread (D : ℝ) : Set ℝ := ⋃ i, Icc (r.left i - D) (r.right i + D)

theorem compact (D : ℝ) : IsCompact (r.spread D) :=
  isCompact_iUnion fun _ => isCompact_Icc

def distance (x : ℝ) := infDist x (r.spread 0)

theorem slope : UnitSlope r.distance := by
  intro x y
  simpa only [Real.dist_eq, one_mul, distance, NNReal.coe_one] using
    (lipschitz_infDist_pt (r.spread 0)).dist_le_mul x y

theorem near (hx : x ∈ Icc 0 L) : r.distance x ≤ T := by
  obtain ⟨i, y, hy, hx'⟩ := r.cover x hx
  have hy' : y ∈ r.spread 0 := mem_iUnion.mpr ⟨i, by simpa using hy⟩
  exact (infDist_le_dist_of_mem hy').trans ((Real.dist_eq x y).le.trans hx')

theorem inside (hx : x ∈ Icc 0 L) (hd : r.distance x ≤ D) : x ∈ r.spread D := by
  have hs : (r.spread 0).Nonempty := by
    obtain ⟨i, y, hy, _⟩ := r.cover x hx
    exact ⟨y, mem_iUnion.mpr ⟨i, by simpa using hy⟩⟩
  obtain ⟨y, hy, he⟩ := (r.compact 0).exists_infDist_eq_dist hs x
  obtain ⟨i, h₁, h₂⟩ := mem_iUnion.mp hy
  unfold distance at hd
  rw [he, Real.dist_eq] at hd
  exact mem_iUnion.mpr ⟨i, by linarith only [h₁, (abs_le.mp hd).1],
    by linarith only [h₂, (abs_le.mp hd).2]⟩

theorem volume_bound (hD : 0 ≤ D) :
    volume.real (r.spread D) ≤ ε * L + 16 * (L / T) * D := by
  refine (measureReal_iUnion_fintype_le
    (fun i => Icc (r.left i - D) (r.right i + D))).trans ?_
  calc
    _ = ∑ i, ((r.right i - r.left i) + 2 * D) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.volume_real_Icc, max_eq_left (by linarith only [r.order i, hD])]
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith only [r.length, mul_le_mul_of_nonneg_right r.count hD]

/-- At height j, leave the first (j+1)B of either shoulder untouched
and only move within three spans of the marked intervals. -/
def offset (B : ℝ) (j : ℕ) : ℝ := (j + 1 : ℝ) * B

def arg (B : ℝ) (j : ℕ) (x : ℝ) :=
  min (depth L x - offset B j) (3 * Layer.span j - r.distance x)

theorem ramp_lip (B : ℝ) (j : ℕ) (x y : ℝ) :
    |gate (Layer.span j) (height j) (r.arg B j x) -
      gate (Layer.span j) (height j) (r.arg B j y)| ≤ height j / Layer.span j * |x - y| := by
  have hs : UnitSlope (r.arg B j) :=
    ((show UnitSlope (depth L) from depth_lip L).sub_const _).min (r.slope.const_sub _)
  exact (gate.lip (Layer.span_pos j) (height_pos j).le _ _).trans
    (mul_le_mul_of_nonneg_left (hs x y) (div_nonneg (height_pos j).le (Layer.span_pos j).le))

def shift (hB : 0 < B) (j : ℕ) : Shift L where
  val x := gate (Layer.span j) (height j) (r.arg B j x)
  nonneg _ := gate.nonneg (Layer.span_pos j) (height_pos j).le _
  lip := ⟨_, r.ramp_lip B j⟩
  near := ⟨offset B j, by unfold offset; positivity, fun _ h =>
    gate.zero (Layer.span_pos j) _ (min_le_of_left_le (sub_nonpos.mpr h))⟩

variable (hB : 0 < B) (j : ℕ)

theorem shift_lip (x y : ℝ) :
    |(r.shift hB j).val x - (r.shift hB j).val y| ≤ height j / Layer.span j * |x - y| :=
  r.ramp_lip B j x y

theorem full (hx : offset B j + Layer.span j ≤ depth L x)
    (hr : r.distance x ≤ 2 * Layer.span j) :
    (r.shift hB j).val x = height j :=
  gate.full (Layer.span_pos j) _ (le_min (by linarith only [hx]) (by linarith only [hr]))

theorem support (hx : x ∈ tsupport (r.shift hB j).val) : offset B j ≤ depth L x :=
  support_depth (f := (r.shift hB j).val) (fun _ h => gate.zero (Layer.span_pos j) _
    (min_le_of_left_le (sub_nonpos.mpr h))) hx

theorem integral :
    (∫ x, (r.shift hB j).val x) ≤
      (ε * L + 48 * (L / T) * Layer.span j) * height j := by
  let D := 3 * Layer.span j
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (Layer.span_pos j).le
  let q := r.shift hB j
  have hout (y : ℝ) (hy : y ∉ r.spread D) : q.val y = 0 := by
    by_cases hu : y ∈ Ioo 0 L
    · have hd : D ≤ r.distance y :=
        le_of_not_gt fun h => hy (r.inside (Ioo_subset_Icc_self hu) h.le)
      exact gate.zero (Layer.span_pos j) _ (min_le_of_right_le (sub_nonpos.mpr hd))
    · exact q.out y hu
  have hc := r.compact D
  have hi : IntegrableOn q.val (r.spread D) :=
    q.continuous.continuousOn.integrableOn_compact hc
  have hj : IntegrableOn (fun _ => height j) (r.spread D) :=
    integrableOn_const hc.measure_lt_top.ne
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine (setIntegral_mono_on hi hj hc.measurableSet (fun _ _ =>
    gate.le (Layer.span_pos j) (height_pos j).le _)).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((r.volume_bound hD).trans_eq ?_) (height_pos j).le
  unfold D
  ring

end Marks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
