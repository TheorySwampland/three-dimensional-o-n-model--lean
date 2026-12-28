module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Bound

/-! The transport is bounded before subtracting the probe term. A
nonzero reference pair has a uniform positive lower bound even though
its lattice normalization may jump. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing)
open Observation.Lattice (value value_eq term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem bounded_transport (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {n : ℕ}
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |transported ν (spacing t) l f| ≤ C := by
  obtain ⟨D, hD, hd⟩ := variation_error l f hν hS
  let F j := Function.update f j (generator (f j))
  choose B hB hb using fun j => mass_bound hν (F j)
  refine ⟨D + ∑ j, B j, add_nonneg hD (Finset.sum_nonneg fun j _ => hB j), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have ha : (spacing t).val ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he := (hd t ha).trans
    (mul_le_of_le_one_right hD (pow_le_one₀ (spacing t).property.le ha))
  rw [transported_eq _ _ _ hν]
  refine (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans
    ((abs_sub_comm _ _).trans_le he))).trans (add_le_add ?_ le_rfl |>.trans_eq (add_comm _ _))
  rw [variation]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← value_eq _ _ hν hS, value, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_term l (F j) ν (spacing t)).norm).trans
    (by simpa only [Real.norm_eq_abs] using hb j (spacing t) l)

theorem lower_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in atTop,
      L ≤ value ν (spacing t) (fun _ => 0) (fun _ : Fin 2 => p) := by
  obtain ⟨L, U, hL, -, hc⟩ := probe_comparable hν hS hp
  refine ⟨L ^ 2, sq_pos_of_pos hL, ?_⟩
  filter_upwards [tendsto_spacing.eventually hc] with t ht
  rw [value_eq _ _ hν hS]
  change _ ≤ variance (boxLaw hν S t) p
  rw [boxLaw, variance_law ν hS]
  exact pow_le_pow_left₀ hL.le ht.1 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
