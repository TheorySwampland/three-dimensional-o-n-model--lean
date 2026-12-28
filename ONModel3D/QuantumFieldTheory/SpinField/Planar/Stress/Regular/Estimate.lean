module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Even

/-!
# The quadratic form on a small window

The physical radius `u` sets the integration unit. The normalized cell
width is `a/u`. This retains all pairs in the same cell and only uses
the off-diagonal envelope of the continuous difference variable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open StatisticalMechanics.PhaseDiagram

namespace SmallWindow

variable {a b : Spacing} {u R p d C : ℝ}

private theorem block_gap {x i j : Site} {v : Pair} (hv : v ∈ block b x (i, j)) :
    ‖v.1 - v.2‖ ≤ b.val * (‖j - i‖ + 1) := by
  change Collision.cell b v.1 = i - x ∧ Collision.cell b v.2 = j - x at hv
  simpa only [hv.1, hv.2, sub_sub_sub_cancel_right, norm_sub_rev v.2] using
    Collision.cell_gap b v.2 v.1

private theorem scaling (hu : 0 < u) (he : a.val = u * b.val) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    u ^ p * (1 + (a.val * (s + 1)) ^ (-p)) = u ^ p + (b.val * (s + 1)) ^ (-p) := by
  have h : 0 ≤ s + 1 := by positivity
  rw [he, mul_assoc, mul_add, mul_one,
      Real.mul_rpow hu.le (mul_nonneg b.property.le h), ← mul_assoc,
      ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem bound_at (hu : 0 < u) (hu' : u ≤ 1) (he : a.val = u * b.val)
    (hp : 0 < p) (hC : 0 < C) (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ y : Site, (z a).val ^ 2 * twoPoint ν y ≤
      C * (1 + (a.val * (‖y‖ + 1)) ^ (-p))) {x i j : Site} {g : Site → ℝ}
    (hi : |g i| ≤ 1) (hj : |g j| ≤ 1) {v : Pair} (hv : v ∈ block b x (i, j))
    (hn : v.1 ≠ v.2) :
    u ^ p * ((z a).val ^ 2 * (|g i| * |g j| * spinTwoPoint ν (j - i))) ≤
      C * (1 + ‖v.1 - v.2‖ ^ (-p)) := by
  have hq : |g i| * |g j| ≤ 1 := (mul_le_of_le_one_left (abs_nonneg _) hi).trans hj
  have ha := (mul_le_of_le_one_left ((Mesh.input_of_free hν).positive.twoPoint_nonneg (j - i)) hq)
  simp only [Threshold.twoPoint_eq] at h
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha
    (sq_nonneg (z a).val)).trans (h (j - i))) (Real.rpow_nonneg hu.le p)).trans ?_
  rw [mul_left_comm, scaling hu he _ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.rpow_le_one hu.le hu' hp.le)
    (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hn) (block_gap hv)
      (neg_nonpos.mpr hp.le))) hC.le

private theorem scale_sum (hu : 0 < u) (he : a.val = u * b.val)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (d : ℝ)
    (Y : Finset Site) (g : Site → ℝ) :
    spinForm ν Y (fun i => |a.val ^ 3 * (z a).val * g i|) =
      ((u ^ (3 - d)) ^ 2) * ((b.val ^ 3) ^ 2 *
       ∑ i ∈ Y, ∑ j ∈ Y,
          u ^ (2 * d) * ((z a).val ^ 2 * (|g i| * |g j| * spinTwoPoint ν (j - i)))) := by
  have hm : u ^ (3 - d) * u ^ d = u ^ (3 : ℕ) := by
    rw [← Real.rpow_add hu, sub_add_cancel]
    norm_num
  have hp : u ^ (2 * d) = (u ^ d) ^ 2 := by
    rw [two_mul, Real.rpow_add hu, ← sq]
  simp only [spinForm, Finset.mul_sum, abs_mul, abs_of_pos (pow_pos hu 3), abs_of_pos (pow_pos b.property 3),
    abs_of_pos (z a).property, he, mul_pow, hp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hm]
  ring

/-- The bound is uniform in the center, the selected sites, and all
coefficients of modulus at most one, including signed coefficients. -/
theorem spinForm_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hd : Δ < d) (hd' : d < 3 / 2) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a : Spacing in atBot, ∀ u : ℝ, ∀ x : Site,
      ∀ Y : Finset Site, ∀ g : Site → ℝ, a.val ≤ u → u ≤ 1 → (∀ y ∈ Y, |g y| ≤ 1) →
      (∀ y ∈ Y, a.val * ‖y - x‖ ≤ R * u) →
      spinForm ν Y (fun y => |a.val ^ 3 * (z a).val * g y|) ≤ L * (u ^ (3 - d)) ^ 2 := by
  have hp : 0 < 2 * d := by linarith only [h.lower, hd]
  obtain ⟨C, hC, hc⟩ := magnetic_lattice_bound hν hS h (p := 2 * d) (by linarith only [hd])
  let B (v : Pair) := C * (1 + ‖v.1 - v.2‖ ^ (-(2 * d)))
  have hi : IntegrableOn B (domain R) :=
    (Collision.integrableOn_envelope hp (by linarith only [hd']) (domain_compact R)).const_mul C
  have hn (v) : 0 ≤ B v := by unfold B; positivity
  let L := ∫ v in domain R, B v
  refine ⟨max 1 L, one_pos.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hc] with a ha u x Y g hu hu' hg hy
  have hu0 := lt_of_lt_of_le a.property hu
  let b : Spacing := ⟨a.val / u, div_pos a.property hu0⟩
  have he : a.val = u * b.val := (mul_div_cancel₀ _ hu0.ne').symm
  have hb : b.val ≤ 1 := (div_le_one hu0).mpr hu
  have hy' (i) (hi : i ∈ Y) : b.val * ‖i - x‖ ≤ R := by
    change a.val / u * _ ≤ _
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hu0).mpr (hy i hi)
  rw [scale_sum hu0 he, mul_comm (max 1 L)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans (pair_bound hb hy' _ hi hn ?_) (le_max_right _ _)
  intro i hi' j hj
  filter_upwards [ae_restrict_of_ae Collision.ae_ne,
    ae_restrict_mem (block_measurable b x (i, j))] with v hv hv'
  exact bound_at hu0 hu' he hp hC hν ha (hg i hi') (hg j hj) hv' hv

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
