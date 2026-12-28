module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Potter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A magnetic row at full resolution

The marked site can be outside the support. Choose a nearest site of the
finite support as origin and use half the rescaled cell width. This keeps
both the integration domain and the comparison with the marked distance
uniform, including when a marked site lies in the support.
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

open QFTInfra.Foundation (Point)
open StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

namespace SmallWindow

variable {a b : Spacing} {u R p C : ℝ} {Y : Finset Site} {x o : Site}

private theorem row_cell (hb : b.val ≤ 1) (hy : ∀ i ∈ Y, b.val * ‖i - o‖ ≤ R)
    (f : Site → ℝ) {B : Point 2 → ℝ}
    (hi : IntegrableOn B (Metric.closedBall 0 (R + 1))) (hn : ∀ v, 0 ≤ B v)
    (he : ∀ i ∈ Y, ∀ v ∈ Critical.cell b (i - o), v ≠ 0 → f i ≤ B v) :
    b.val ^ 3 * (∑ i ∈ Y, f i) ≤ ∫ v in Metric.closedBall 0 (R + 1), B v := by
  let D (i) := Critical.cell b (i - o)
  have hm (i) : MeasurableSet (D i) :=
    (measurableSet_singleton _).preimage (measurable_translationSite b)
  have hd : (Y : Set Site).PairwiseDisjoint D := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    change Collision.cell b v = i - o at hi
    change Collision.cell b v = j - o at hj
    exact hij (sub_left_inj.mp (hi.symm.trans hj))
  have hu : (⋃ i ∈ Y, D i) ⊆ Metric.closedBall 0 (R + 1) :=
    Set.iUnion₂_subset fun i hx => cell_bound hb (hy i hx)
  have hc (i) (hx : i ∈ Y) := hi.mono_set (cell_bound hb (hy i hx))
  have hz : ∀ᵐ v : Point 2, v ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  refine le_trans ?_ (setIntegral_mono_set hi (.of_forall hn) (.of_forall fun _ => @hu _))
  rw [integral_biUnion_finset _ (fun i _ => hm i) hd hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hx => ?_
  have hv := (measure_mono (μ := volume) (cell_bound hb (hy i hx))).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  have hl : ∀ᵐ v ∂volume.restrict (D i), f i ≤ B v := by
    filter_upwards [ae_restrict_mem (hm i), ae_restrict_of_ae hz] with v hv hv'
    exact he i hx v hv hv'
  have ht := integral_mono_ae (integrableOn_const hv.ne) (hc i hx) hl
  simpa only [D, setIntegral_const, Measure.real_def, volume_cell, smul_eq_mul] using ht

private theorem row_gap (he : a.val = 2 * u * b.val) (hu : 0 < u)
    {i j : Site} (hij : ‖j - x‖ ≤ ‖i - x‖)
    {v : Point 2} (hv : v ∈ Critical.cell b (i - j)) :
    u * ‖v‖ ≤ a.val * (‖i - x‖ + 1) := by
  change Collision.cell b v = i - j at hv
  have h := Collision.rounded_dist b v
  rw [Collision.rounded, hv, dist_comm, dist_eq_norm] at h
  have hs := norm_le_norm_sub_add v (latticePoint b.val (i - j))
  rw [norm_sample_site] at hs
  have ht := norm_sub_le_norm_sub_add_norm_sub i x j
  rw [norm_sub_rev x j] at ht
  have hk : ‖i - j‖ ≤ 2 * ‖i - x‖ := by linarith only [ht, hij]
  have hl : ‖v‖ ≤ 2 * b.val * (‖i - x‖ + 1) := by
    linarith only [h, hs, (show 0 < b.val from b.property),
      mul_le_mul_of_nonneg_left hk b.property.le]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hl hu.le).trans_eq (by ring)

private theorem row_envelope (hp : 0 < p) (hu : 0 < u) (hu' : u ≤ 1)
    (hC : 0 < C) {x : Site} {v : Point 2} (hv : v ≠ 0)
    (hg : u * ‖v‖ ≤ a.val * (‖x‖ + 1))
    (hh : (z a).val ^ 2 * twoPoint ν x ≤ C * (1 + (a.val * (‖x‖ + 1)) ^ (-p))) :
    u ^ p * ((z a).val ^ 2 * twoPoint ν x) ≤ C * (1 + ‖v‖ ^ (-p)) := by
  have hm := Real.rpow_le_rpow_of_nonpos (mul_pos hu (norm_pos_iff.mpr hv)) hg
    (neg_nonpos.mpr hp.le)
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hC.le))
    (Real.rpow_nonneg hu.le p)).trans ?_
  rw [mul_left_comm, mul_add, mul_one, Real.mul_rpow hu.le (norm_nonneg _), ← mul_assoc,
    ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_one hu.le hu' hp.le) le_rfl) hC.le

private theorem row_volume (hu : 0 < u) (he : a.val = 2 * u * b.val)
    (p : ℝ) (Y : Finset Site) (f : Site → ℝ) :
    a.val ^ 3 * (∑ i ∈ Y, f i) = (2 ^ 3 * u ^ (3 - p)) *
      (b.val ^ 3 * ∑ i ∈ Y, u ^ p * f i) := by
  have hm : u ^ (3 - p) * u ^ p = u ^ (3 : ℕ) := by
    rw [← Real.rpow_add hu, sub_add_cancel]
    norm_num
  rw [he, mul_pow, mul_pow, ← Finset.mul_sum, ← hm]
  ring

/-- Row bound on an arbitrary finite window. Its reference center `o`
and the marked point `x` are independent. -/
theorem magnetic_row_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ u : ℝ, ∀ o x : Site,
      ∀ Y : Finset Site, a.val ≤ u → u ≤ 1 →
      (∀ y ∈ Y, a.val * ‖y - o‖ ≤ R * u) →
      a.val ^ 3 * (∑ y ∈ Y, (z a).val ^ 2 * twoPoint ν (y - x)) ≤ L * u ^ (3 - p) := by
  have hp₀ : 0 < p := by linarith only [h.lower, hp]
  obtain ⟨C, hC, hc⟩ := magnetic_lattice_bound hν hS h hp
  let D := Metric.closedBall (0 : Point 2) (R + 1)
  have hD : IsCompact D := isCompact_closedBall _ _
  let B (v : Point 2) := C * (1 + ‖v‖ ^ (-p))
  have hs : IntegrableOn (fun v : Point 2 => ‖v‖ ^ (-p)) D := by
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    refine LocallyIntegrable.integrableOn_isCompact ?_ hD
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := p) (by omega)
      (by simpa [hdim]) (Eventually.of_forall fun v => ?_)
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have hi : IntegrableOn B D :=
    ((integrableOn_const (C := (1 : ℝ)) hD.measure_lt_top.ne).add hs).const_mul C
  have hn (v) : 0 ≤ B v := by unfold B; positivity
  let L := max 1 (∫ v in D, B v)
  have hL : 0 < L := one_pos.trans_le (le_max_left _ _)
  refine ⟨2 ^ 3 * L, by positivity, ?_⟩
  filter_upwards [hc] with a ha u o x Y hu hu' hy
  have hu₀ := a.property.trans_le hu
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · rw [Finset.sum_empty, mul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hu₀.le _)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Y (fun y => ‖y - x‖) hY
  let b : Spacing := ⟨a.val / (2 * u), div_pos a.property (mul_pos two_pos hu₀)⟩
  have he : a.val = 2 * u * b.val := (mul_div_cancel₀ _ (mul_pos two_pos hu₀).ne').symm
  have hb : b.val ≤ 1 := (div_le_one (mul_pos two_pos hu₀)).mpr
    (by linarith only [hu, (show 0 < u from hu₀)])
  have hY' (i) (hi : i ∈ Y) : b.val * ‖i - j‖ ≤ R := by
    change a.val / (2 * u) * _ ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos hu₀)]
    have ht := norm_sub_le_norm_sub_add_norm_sub i o j
    rw [norm_sub_rev o j] at ht
    linarith only [hy i hi, hy j hj, mul_le_mul_of_nonneg_left ht a.property.le]
  rw [row_volume hu₀ he p, mul_right_comm (2 ^ 3 : ℝ) L]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (Real.rpow_nonneg hu₀.le _))
  refine le_trans (row_cell hb hY' _ hi hn ?_) (le_max_right _ _)
  intro i hi' v hv hv'
  exact row_envelope hp₀ hu₀ hu' hC hv' (row_gap he hu₀ (hmin i hi') hv) (ha (i - x))

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
