module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Local

/-! Construct the two-cut comparison from protected records and local
coloured-cluster data. In this version the pointwise density bounds
hold on the chosen lattice and there is no additive error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open MeasureTheory
open NonGaussian (betaChi)
open Thermal.Ring (inner)
open scoped ENNReal

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] {B K n : ℕ} {β : ℝ}

/-- The single-cut record can depend on which colour-sign pair is
missing and which endpoint is retained. Its two costs are bounded by
the same constant for all eight choices. -/
theorem Cut.of_record (v : Belt Ω B K) (a : Trial Ω) (z : Cost) (hn : Ring.Fits B K n)
    (P : ProbabilityMeasure Ω)
    (hfinite : IsFiniteMeasure (a.tilt v.spin (v.law n β)))
    (hfee : ∀ e, Measurable (a.fee v.spin e))
    (hread : ∀ e, Integrable (fun ω => a.wall e (v.spin ω)) (v.law n β).toMeasure)
    (hmiss : ∀ k, MeasurableSet (a.miss k)) (hsuccess : MeasurableSet a.success)
    (hdel : Record Z (v.law n betaChi).toMeasure (v.law n β).toMeasure a.good
      (fun ω => ENNReal.ofReal (a.wall false (v.spin ω) * a.wall true (v.spin ω))) z.deletion)
    (hsingle : ∀ k e, ∃ (Q : ProbabilityMeasure Ω) (A D : ℝ),
      0 ≤ A ∧ 0 ≤ D ∧ A * D ≤ z.single ∧
      Nonempty (Record X ((v.law n β).toMeasure.withDensity (a.fee v.spin (!e)))
        Q.toMeasure (a.miss k) (a.fee v.spin e) A) ∧
      Nonempty (Record Y Q.toMeasure (v.law n β).toMeasure (a.miss k) (a.fee v.spin e) D))
    (hdouble : ∃ (u w : Ω → ℝ≥0∞) (A D H : ℝ) (r : ℝ≥0∞),
      0 ≤ A ∧ 0 ≤ D ∧ 0 ≤ H ∧ A * D * H ≤ z.double ∧
      (a.fee v.spin false ≤ᵐ[(v.law n β).toMeasure] ENNReal.ofReal A • w) ∧
      (a.fee v.spin true ≤ᵐ[(v.law n β).toMeasure] ENNReal.ofReal D • u) ∧
      r ≤ ENNReal.ofReal H ∧
      ((v.law n β).toMeasure.withDensity (w * u)) a.success = r * P.toMeasure a.success)
    {c : Ω → Colour.Cluster} (hcolour : Colour.Bound v.spin P c (inner B K) n)
    (hlocal : ∀ᵐ ω ∂P.toMeasure, Colour.Compatible (c ω) (v.spin ω) ∧
      ∃ u w : Colour.Local, u.Refines (c ω) ∧ w.Refines (c ω) ∧
        (ω ∈ a.endpoint false → u.Good (inner B K) n z.mass (v.spin ω)) ∧
        (ω ∈ a.endpoint true → w.Good 1 n z.mass (v.spin ω)) ∧
        (∀ k : Colour.Leg, ω ∉ a.miss (finTwoEquiv k.1, k.2) → Colour.Through u w (c ω) k))
    (hginibre : pairing v.spin P (inner B K) n ≤ pairing v.spin (v.law n β) (inner B K) n) :
    Cut v a z n β 0 P := by
  refine ⟨hfinite, a.deletion_of_record v.spin _ _ z.deletion_pos.le hfinite hdel,
    ?_, ?_, hcolour.local_event v.measurable (Ring.inner_pos v.collar v.size)
      (lt_of_lt_of_le (by decide : 0 < 2) hn.outer_steps) z.mass_pos.le a hsuccess hlocal,
    hginibre⟩
  · intro k e
    obtain ⟨Q, A, D, hA, hD, hcost, ⟨hcut⟩, ⟨hpred⟩⟩ := hsingle k e
    rw [add_zero]
    refine (a.missing_of_record v.spin _ Q k e hfee (hmiss k) (hread e) hA hD hcut hpred).trans ?_
    exact mul_le_mul_of_nonneg_right hcost (integral_nonneg fun ω => a.nonneg e (v.spin ω))
  · obtain ⟨u, w, A, D, H, r, hA, hD, hH, hcost, hi, ho, hr, hc⟩ := hdouble
    rw [add_zero]
    exact (a.double_of_density v.spin _ P u w hA hD hH hi ho hr hc).trans
      (mul_le_mul_of_nonneg_right hcost measureReal_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
