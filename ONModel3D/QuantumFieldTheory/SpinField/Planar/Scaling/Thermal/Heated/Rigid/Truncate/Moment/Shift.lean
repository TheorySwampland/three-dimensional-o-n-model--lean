module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Difference
public import Mathlib.Analysis.Convex.Jensen

/-! Controlling moments under a common translation and an average of translates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {β H : ℝ} {X Y : Observable} {d r p s : ℕ}

theorem two_power {u v w : ℝ} (h : |u| ≤ |v|+|w|) (p : ℕ) :
    |u|^p ≤ 2^p * (|v|^p + |w|^p) := by
  rcases le_total |v| |w| with h' | h'
  · refine (pow_le_pow_left₀ (abs_nonneg _) (h.trans (show |v|+|w| ≤ 2*|w| by linarith)) p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (abs_nonneg _) (h.trans (show |v|+|w| ≤ 2*|v| by linarith)) p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem two_moment {Z : Observable} (β : ℝ) (s p : ℕ) (hX : Continuous X) (hY : Continuous Y)
    (hZ : Continuous Z) (h : ∀ σ, |Z σ| ≤ |X σ|+|Y σ|) :
    normMoment β s p Z ≤ 2^p * (normMoment β s p X + normMoment β s p Y) := by
  have hi {T : Observable} (hT : Continuous T) :=
    (IsBoundedObservable.of_continuous (hT.abs.pow p)).integrable (freeCube β s)
  refine (integral_mono (hi hZ) (((hi hX).add (hi hY)).const_mul ((2:ℝ)^p))
    fun σ => two_power (h σ) p).trans_eq ?_
  rw [integral_const_mul,integral_add' (hi hX) (hi hY)]
  rfl

theorem average_moment (hX : Continuous X) (d r : ℕ)
    (h : ∀ u ∈ box d, normMoment β s p (shift (cell r u) X) ≤ H) :
    normMoment β s p (sparse d r X) ≤ H := by
  let a := (count d)⁻¹
  have ha : 0 < a := inv_pos.mpr (count_pos d)
  have ha' : ∑ _u ∈ box d, a = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (count_pos d).ne'
  let F (u : Site) (σ : SpinConfiguration 2) := a * |shift (cell r u) X σ|^p
  have hu (σ) : |sparse d r X σ| ^ p ≤ ∑ u ∈ box d, F u σ := by
    have hh : |sparse d r X σ| ≤ ∑ u ∈ box d, a • |shift (cell r u) X σ| := by
      rw [sparse_apply,abs_mul,abs_of_pos ha]
      simp only [smul_eq_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) ha.le
    refine (pow_le_pow_left₀ (abs_nonneg _) hh p).trans ?_
    exact (convexOn_pow p).map_sum_le (fun _ _ => ha.le) ha'
      (fun u _ => abs_nonneg (shift (cell r u) X σ))
  have hi (u : Site) : Integrable (F u) (freeCube β s).toMeasure :=
    ((IsBoundedObservable.of_continuous ((shift_continuous (cell r u) hX).abs.pow p)).integrable
      (freeCube β s)).const_mul a
  refine (integral_mono
    ((IsBoundedObservable.of_continuous ((average_continuous d r hX).abs.pow p)).integrable _)
    (integrable_finsetSum _ fun u _ => hi u) hu).trans ?_
  rw [integral_finsetSum _ fun u _ => hi u]
  calc
    _ ≤ ∑ _u ∈ box d, a * H := by
      refine Finset.sum_le_sum fun u hu' => ?_
      unfold F
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h u hu') ha.le
    _ = H := by rw [← Finset.sum_mul,ha',one_mul]

theorem shift_bound (hX : Continuous X) {l : ℕ} (x : Site) (hx : x ∈ box l)
    (h : ∀ y ∈ box (l + reach d r), normMoment β s p (shift y X) ≤ H) :
    normMoment β s p (shift x (X - sparse d r X)) ≤ 2^(p+1) * H := by
  rw [shift_sub,shift_sparse]
  have hc := shift_continuous x hX
  have hx' := h x (Cut.box_subset (Nat.le_add_right ..) hx)
  have hu := average_moment (β := β) (s := s) (p := p) (H := H) hc d r (fun u hu => by
    rw [shift_shift,add_comm]
    exact h _ (Stress.Fixed.Construction.Displacement.add_mem hx (cell_inside r hu)))
  refine (two_moment β s p hc (average_continuous d r hc)
    (hc.sub (average_continuous d r hc)) (fun σ => abs_sub _ _)).trans ?_
  rw [pow_succ,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hx' hu) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
