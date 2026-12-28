module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# The two-color observation on the outer annulus
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology

namespace Weak


open StatisticalMechanics.PhaseDiagram.Pressure (box_card box_mem_iff)
open Threshold (boxSum_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {D T : ℝ}

def site (r : ℕ) (i : Index r) := i.1.val

def color (r : ℕ) (i : Index r) := i.2

theorem nonempty (hr : 1 ≤ r) : Nonempty (Index r) := by
  let x : Site := fun _ => 2 * (r : ℤ)
  refine ⟨⟨⟨x, ?_⟩, 0⟩⟩
  rw [band, Finset.mem_sdiff, box_mem_iff, box_mem_iff]
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · unfold x
    omega
  · have := h 0
    unfold x at this
    omega

theorem size (hr : 1 ≤ r) :
    (Fintype.card (Index r) : ℝ) ≤ 16 * ((2 * (3*r) : ℕ) : ℝ)^3 := by
  have hb : (band r).card ≤ (2 * (2 * (3*r)))^3 := by
    refine (Finset.card_le_card (show band r ⊆ box (3*r) from Finset.sdiff_subset)).trans ?_
    rw [box_card]
    exact Nat.pow_le_pow_left (by omega) _
  have hc : Fintype.card (Index r) ≤ 16 * (2 * (3*r))^3 := by
    change Fintype.card (↥(band r) × Fin 2) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.mul_le_mul_right 2 hb).trans_eq (by ring)
  exact_mod_cast hc

theorem energy (ν : ProbabilityMeasure (SpinConfiguration 2)) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (h : (∑ x ∈ box (2*(3*r)), twoPoint ν x ^ 2) ≤
      D * (boxSum ν (2*(3*r)) ^ 2 / ((2*(3*r) : ℕ) : ℝ)^3)) :
    (∑ i, ∑ j, covariance (site r) (color r) ν i j ^ 2) ≤
      (Real.sqrt (4 * D) * boxSum ν (2*(3*r)))^2 := by
  let R := 2*(3*r)
  let X := boxSum ν R
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (show 0 < R by unfold R; omega)
  have he (i : Index r) : (∑ j, covariance (site r) (color r) ν i j ^ 2) ≤
      (1/2 : ℝ)^2 * (D * (X^2 / (R : ℝ)^3)) := by
    have hh : ∀ x ∈ band r, x - i.1.val ∈ box R := by
      intro x hx
      rw [mem_box_norm]
      refine (norm_sub_le _ _).trans ?_
      have ha := mem_box_norm.mp (Finset.mem_sdiff.mp hx).1
      have hb := mem_box_norm.mp (Finset.mem_sdiff.mp i.1.property).1
      unfold R
      push_cast at ha hb ⊢
      linarith only [ha,hb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((translated_square ν hh).trans h) (sq_nonneg _))
    simpa only [covariance, site, color, one_div_mul_eq_div] using!
      (sparse_square (r := r) i.2 (1/2) (fun x => twoPoint ν (x-i.1.val))).le
  refine (Finset.sum_le_sum fun i _ => he i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (size hr) (by positivity :
    0 ≤ (1/2 : ℝ)^2 * (D * (X^2 / (R : ℝ)^3)))).trans_eq ?_
  change 16 * (R : ℝ)^3 * ((1/2 : ℝ)^2 * (D * (X^2 / (R : ℝ)^3))) = 4 * D * X^2
  field_simp
  ring

theorem second_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ) :
    Gaussian.second ν.toMeasure (signal ν T r) =
      ∫ p, Real.exp (2 * amplitude ν T r ^ 2 * replica (site r) (color r) p)
        ∂ν.toMeasure.prod ν.toMeasure := by
  unfold Gaussian.second
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [Gaussian.cross]
  rw [sq, ← Real.exp_add, ← two_mul, mul_assoc]
  refine congrArg Real.exp (congrArg (2 * ·) ?_)
  rw [replica, Finset.mul_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [site, color, signal]
  ring

/-- The factor two in the exponent comes from the squared overlap likelihood. -/
theorem second (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (h : (∑ x ∈ box (2*(3*r)), twoPoint ν x ^ 2) ≤
      D * (boxSum ν (2*(3*r)) ^ 2 / ((2*(3*r) : ℕ) : ℝ)^3))
    (ht : 2 * T^2 * Real.sqrt (4*D) ≤ 1/2) :
    Gaussian.second ν.toMeasure (signal ν T r) ≤ 2 := by
  let _ : Nonempty (Index r) := nonempty hr
  have hx := boxSum_pos hν (2*(3*r))
  rw [second_eq]
  refine replica_exp (site r) (color r) hν
    (mul_nonneg (Real.sqrt_nonneg _) hx.le) (energy ν hr hD h) (by positivity) ?_
  rw [amplitude, div_pow, Real.sq_sqrt hx.le]
  exact le_trans (le_of_eq (by field_simp)) ht

theorem choose {T C : ℝ} (ht : 0 < T) (hc : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ a < 2 ∧ 2 * (a*T)^2 * C ≤ 1/2 := by
  let a := min 1 (Real.sqrt (1/(4*C)) / T)
  have ha : 0 < a := by unfold a; positivity
  have hl : a * T ≤ Real.sqrt (1/(4*C)) := (le_div_iff₀ ht).mp (min_le_right ..)
  have h := pow_le_pow_left₀ (mul_pos ha ht).le hl 2
  rw [Real.sq_sqrt (by positivity)] at h
  refine ⟨a, ha, lt_of_le_of_lt (min_le_left ..) one_lt_two, ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) hc.le).trans_eq ?_
  field_simp
  norm_num

end Weak

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : ℝ}

theorem weak_of_bubble (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D)
    (h : ∀ r : ℕ, 1 ≤ r → (∑ x ∈ box r, twoPoint ν x ^ 2) ≤
      D * (boxSum ν r ^ 2 / (r:ℝ)^3)) : Weak ν := by
  intro T ht
  obtain ⟨a,ha,hb,hs⟩ := Weak.choose ht (by positivity : 0 < Real.sqrt (4*D))
  refine ⟨a, 2, ha, hb, zero_le_two, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact Weak.second hν hr hD.le (h _ (by omega)) hs

/-- The low-amplitude second moment required for recovery of the
uncompressed report. -/
theorem weak (hν : IsFreeBoundaryState betaChi ν) {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) : Weak ν := by
  obtain ⟨D, hD, hb⟩ := bubble_le hν hη hL hg
  exact weak_of_bubble hν hD hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White
end
