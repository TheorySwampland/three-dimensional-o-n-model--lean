module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Straight
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A neighbourhood of a compact arc, viewed from a pole outside the arc,
is contained in a strip whose height is linear in the width of the
neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology

open Thin (slit)

variable {x a c d R : ℝ} {S : Set Circle}

/-- The open d-neighbourhood of the arc of radius R subtended by S. -/
def fringe (R d : ℝ) (S : Set Circle) : Set ℂ :=
  {z | ∃ p ∈ S, dist z (R • (p:ℂ)) < d}

theorem fringe_open (R d : ℝ) (S : Set Circle) : IsOpen (fringe R d S) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨p,hp,hz⟩ := hz
  exact mem_of_superset (isOpen_ball.mem_nhds hz) (fun y hy => ⟨p,hp,hy⟩)

theorem fringe_bounded (R d : ℝ) (S : Set Circle) : Bornology.IsBounded (fringe R d S) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨d+‖R‖,?_⟩
  rintro z ⟨p,hp,hz⟩
  have ht := dist_triangle z (R • (p:ℂ)) 0
  rw [dist_zero_right,dist_zero_right,norm_smul,Circle.norm_coe,mul_one] at ht
  exact ht.trans (add_le_add hz.le le_rfl)

private theorem thin_height {v : Circle} {y : ℂ} (hv : (v:ℂ) ≠ -I) (hd : 0 < d)
    (hlo : d ≤ dist (v:ℂ) (-I)) (hy : dist y v < d/2) :
    |(flatten y).im| ≤ 2 * (dist y v / (d/2*d)) := by
  have hl : d/2 < dist y (-I) := by
    have h := dist_triangle (v:ℂ) y (-I)
    rw [dist_comm y] at hy
    linarith only [h,hy,hlo]
  have hn : y ≠ -I := ne_of_apply_ne (fun w => dist w (-I))
    (by rw [dist_self]; exact ((half_pos hd).trans hl).ne')
  have he : (flatten v).im = 0 := by
    have h := flatten_height hv
    rw [Circle.norm_coe,one_pow,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (mt eq_neg_of_add_eq_zero_left hv)))
  have hh := Complex.abs_im_le_norm (flatten y - flatten v)
  rw [Complex.sub_im,he,sub_zero,← Complex.dist_eq,dist_flatten hn hv] at hh
  rw [Complex.dist_eq,sub_neg_eq_add] at hl hlo
  exact hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left dist_nonneg (by positivity) (mul_le_mul hl.le hlo hd.le (norm_nonneg _)))
    zero_le_two)

theorem Placed.tube (p : Placed S x a) (hS : IsCompact S) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ fringe 1 (c*h) S,
      y ≠ -I ∧ flatten y ∈ slit x a (C*h) := by
  let K : Set ℂ := ((↑) : Circle → ℂ) '' S
  have hk : IsCompact K := hS.image continuous_subtypeVal
  let U : Set ℂ := {z | z ≠ -I ∧ |(flatten z).re - x| < a}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have ht : ContinuousAt (fun y => |(flatten y).re - x|) z :=
      ((Complex.continuous_re.continuousAt.comp (continuousAt_flatten hz.1)).sub continuousAt_const).abs
    exact inter_mem (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz.1)
      (ht.preimage_mem_nhds (Iio_mem_nhds hz.2))
  obtain ⟨d,hd,hu⟩ := hk.exists_thickening_subset_open ho (by
    rintro _ ⟨v,hv,rfl⟩
    exact p v hv)
  refine ⟨2 * (c/(d/2*d)),by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos (half_pos hd) hc))] with h hh
  have h₁ := (lt_div_iff₀' hc).mp (show h < d/2/c from hh)
  rintro y ⟨v,hv,hy⟩
  rw [one_smul] at hy
  have h₂ : (v:ℂ) ∈ K := ⟨v,hv,rfl⟩
  have h₃ := hu (mem_thickening_iff.mpr ⟨_,h₂,hy.trans (h₁.trans (half_lt_self hd))⟩)
  have hl : d ≤ dist (v:ℂ) (-I) := by
    rw [dist_comm]
    exact le_of_not_gt fun h => (hu (mem_thickening_iff.mpr ⟨_,h₂,h⟩)).1 rfl
  refine ⟨h₃.1,h₃.2,(thin_height (p _ hv).1 hd hl (hy.trans h₁)).trans_lt ?_⟩
  rw [mul_assoc (2:ℝ) (c/(d/2*d)),div_mul_eq_mul_div c _ h]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hy (by positivity)) two_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart
