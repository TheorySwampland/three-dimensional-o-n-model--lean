module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
public import MaximalCorrelation.Axis
public import MaximalCorrelation.Curvature
import MaximalCorrelation.TwoBlock

/-! Axial comparison and midpoint log convexity of the dot product for a
reflection positive state of any number of components, infrared/scale.md (3).
The site and bond mirrors are both needed for integer midpoints with
arbitrary parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState axisReflection
  exists_dist_eq_coord)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The properties of the state used for the comparison of two radii. -/
structure Regular (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  reflection : IsReflectionPositiveState ν.toMeasure
  symmetric : IsSpinSymmetric ν
  nonneg : ∀ x, 0 ≤ spinTwoPoint ν x

def first (N : ℕ+) : Fin N := ⟨0,N.pos⟩

/-- The full spin correlation at distance r on the first coordinate axis. -/
def axial (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) : ℝ :=
  spinTwoPoint ν (Pi.single 0 (r : ℤ))

private theorem mirror_sub (x : Site) (i : Fin 3) (k : ℤ) :
    x - (Normal.axis i).mirror k x = Pi.single i (2 * x i - k) := by
  rw [Normal.axis_mirror]
  funext j
  by_cases h : j = i
  · subst j
    simp [axisReflection]
    ring
  · simp [axisReflection,h]

namespace Regular

variable (hν : Regular ν)
include hν

theorem axial_nonneg (r : ℕ) : 0 ≤ axial ν r := hν.nonneg _

/-- Reflect the two sites separately in a plane lying between them. -/
theorem sq_le_mirror (x : Site) (i : Fin 3) {k : ℤ} (hk : 0 ≤ k) (hx : k ≤ 2 * x i) :
    spinTwoPoint ν x ^ 2 ≤
      spinTwoPoint ν (Pi.single i (2 * x i - k)) * spinTwoPoint ν (Pi.single i k) := by
  have hr := hν.reflection
  have hs := hν.symmetric
  let n := Normal.axis i
  have h0 : Set.MapsTo (n.mirror k) {(0 : Site)} {z | k ≤ n.ht z} := by
    rintro y (rfl : y = 0)
    change k ≤ n.ht (n.mirror k 0)
    rw [n.ht_mirror,map_zero]
    omega
  have h := (n.mirror_positive hr k).covariance_sq_le_of_opposite
    (n.mirror_preserving hr k) (n.mirror_involutive k)
    (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
    (Set.finite_singleton 0) h0 (spinSignal_local ν (first N) x) (spinSignal_local ν (first N) 0)
  change covariance (spinSignal (first N) x) (spinSignal (first N) 0) ν.toMeasure ^ 2 ≤
    covariance (spinSignal (first N) x) (spinSignal (first N) (n.mirror k x)) ν.toMeasure *
    covariance (spinSignal (first N) 0) (spinSignal (first N) (n.mirror k 0)) ν.toMeasure at h
  simp only [hs.covariance_signal hr.stationary,n,mirror_sub] at h
  simp only [sub_zero,Pi.zero_apply,mul_zero,zero_sub,Pi.single_neg,
    spinTwoPoint_neg hr.stationary] at h
  exact h

theorem axial_antitone : Antitone (axial ν) := by
  have hr := hν.reflection
  have hs := hν.symmetric
  have h := (Normal.axis 0).pair_antitone hr (k := 0) (Set.finite_singleton (0 : Site))
    (Set.singleton_subset_iff.mpr (show (0 : ℤ) ≤ (Normal.axis 0).ht 0 by simp))
    (spinSignal_local ν (first N) 0)
  intro r s hrs
  have he := h hrs
  simp only [hs.pair_signal hr.stationary,mirror_sub] at he
  simp only [Pi.zero_apply,mul_zero,zero_sub,neg_neg] at he
  exact he

theorem axial_logConvex (m n : ℕ) : axial ν (m+n) ^ 2 ≤ axial ν m * axial ν (m+2*n) := by
  have h := hν.sq_le_mirror (Pi.single 0 ((m+n : ℕ) : ℤ)) 0
    (Int.natCast_nonneg m) (by rw [Pi.single_eq_same]; omega)
  rw [Pi.single_eq_same,show (2 : ℤ) * ↑(m+n) - m = ↑(m+2*n) by omega,mul_comm] at h
  exact h

theorem axial_eq (i : Fin 3) (r : ℕ) : spinTwoPoint ν (Pi.single i (r : ℤ)) = axial ν r := by
  have hc : HasCubicSymmetry ν := hν.reflection.cubic
  have he : (fun j => (Pi.single i (r : ℤ) : Site) (Equiv.swap 0 i j)) =
      Pi.single 0 (r : ℤ) := by
    funext j
    by_cases h : j = 0
    · simp [h]
    have hj : Equiv.swap 0 i j ≠ i :=
      fun e => h ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_left 0 i).symm))
    rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne h]
  have h := hc.twoPoint.1 (Pi.single i (r : ℤ)) i
  rw [he] at h
  exact h.symm

theorem le_axial (x : Site) (i : Fin 3) : spinTwoPoint ν x ≤ axial ν (x i).natAbs := by
  have ha (y : Site) (hy : 0 ≤ y i) : spinTwoPoint ν y ≤ axial ν (y i).natAbs := by
    have h := hν.sq_le_mirror y i hy (by omega)
    rw [show 2 * y i - y i = y i by ring,← sq] at h
    rw [← hν.axial_eq i,Int.natCast_natAbs,abs_of_nonneg hy]
    exact le_of_sq_le_sq h (hν.nonneg _)
  rcases le_total 0 (x i) with h | h
  · exact ha x h
  · have he := ha (-x) (by simpa)
    rwa [spinTwoPoint_neg hν.reflection.stationary,Pi.neg_apply,Int.natAbs_neg] at he

theorem le_axis {v : ℕ} {x : Site} (h : (v : ℝ) ≤ ‖x‖) :
    spinTwoPoint ν x ≤ axial ν v := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x 0
  simp only [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero] at hi
  rw [hi] at h
  have ht : (v : ℤ) ≤ |x i| := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at ht
  exact (hν.le_axial x i).trans (hν.axial_antitone (Int.ofNat_le.mp ht))

theorem reflect_zero (x : Site) (i : Fin 3) :
    spinTwoPoint ν (axisReflection i 0 x) = spinTwoPoint ν x := by
  have hc : HasCubicSymmetry ν := hν.reflection.cubic
  rw [← hc.twoPoint.2 x i]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [axisReflection]
  · simp [axisReflection,h]

theorem abs_coord (x : Site) : spinTwoPoint ν (fun i => |x i|) = spinTwoPoint ν x := by
  let fixSign (i : Fin 3) (v : Site) := Function.update v i |v i|
  have h (i : Fin 3) (v : Site) : spinTwoPoint ν (fixSign i v) = spinTwoPoint ν v := by
    rcases le_total 0 (v i) with hi | hi
    · simp [fixSign,abs_of_nonneg hi]
    · simpa only [fixSign,abs_of_nonpos hi,axisReflection,zero_sub] using hν.reflect_zero v i
  have he : (fun i => |x i|) = fixSign 2 (fixSign 1 (fixSign 0 x)) := by
    funext i
    fin_cases i <;> simp [fixSign]
  rw [he,h,h,h]

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop
end
