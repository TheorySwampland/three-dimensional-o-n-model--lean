module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Completion preserves the locally readable square-integrable functions.
Approximation by a continuous magnetic cylinder preserves the unit bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation

open Filter MeasureTheory QFTInfra.Foundation Critical
open Strong.Magnetic (info info_le record)
open Strong.Exterior (Cylinder)
open Block.Refresh (clip clip_bound clip_eq)

variable {μ : FieldLaw 2} {X : Field 2 → ℝ}

/-- The conditional expectation uses the same tests before and after adjoining ambient null events. -/
theorem read_completed (hX : Integrable X μ.toMeasure) {m : MeasurableSpace (Field 2)}
    (hm : m ≤ ambient)
    (hx : AEStronglyMeasurable[completed μ m] X (@ProbabilityMeasure.toMeasure (Field 2) ambient μ)) :
    AEStronglyMeasurable[m] X (@ProbabilityMeasure.toMeasure (Field 2) ambient μ) := by
  let _ : MeasurableSpace (Field 2) := ambient
  let ρ := μ.toMeasure
  have hcomp : ρ[X | m] =ᵐ[ρ] ρ[X | completed μ m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (completed_le μ m) hX
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      ((stronglyMeasurable_condExp (m := m)).mono (le_completed hm)).aestronglyMeasurable
    rintro A ⟨⟨B,hB,hAB⟩,_⟩ _
    rw [setIntegral_congr_set hAB,setIntegral_congr_set hAB,setIntegral_condExp hm hX hB]
  exact (stronglyMeasurable_condExp (m := m)).aestronglyMeasurable.congr
    (hcomp.trans (condExp_of_aestronglyMeasurable' (completed_le μ m) hx hX))

theorem read_neighborhood {K : Set ℂ} {d : ℝ} (hd : 0 < d) (hX : Integrable X μ.toMeasure)
    (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure) :
    AEStronglyMeasurable[info (Metric.thickening d (planeLift '' K))] X μ.toMeasure :=
  read_completed hX (info_le _) (hx.mono (completed_mono (Separation.Boundary.germ_le hd)))

/-- A bounded magnetic observation has locally supported cylinder approximations in the same range. -/
theorem dense_bounded {U : Set (Point 2)} {ε : ℝ}
    (hx : AEStronglyMeasurable[info U] X μ.toMeasure) (hX : MemLp X 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) (hε : 0 < ε) :
    ∃ Y : Field 2 → ℝ, Cylinder U Y ∧ (∀ ω, |Y ω| ≤ 1) ∧
      (∫ ω, (X ω-Y ω)^2 ∂μ.toMeasure) < ε := by
  obtain ⟨Z,hZ,herr⟩ := Plane.dense hx hX hε
  have hZp := hZ.memLp μ.toMeasure
  obtain ⟨s,P,rfl⟩ := hZ
  let C := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => clip (P z))
    ((continuous_const.max (continuous_const.min P.continuous)) : Continuous (fun z => clip (P z)))
    1 (fun z => (Real.norm_eq_abs _).trans_le (clip_bound (P z)))
  let Y (ω : Field 2) := C (s.restrict (record U ω))
  have hY : Cylinder U Y := ⟨s,C,rfl⟩
  have hl : LipschitzWith 1 clip := (LipschitzWith.id.const_min (1:ℝ)).const_max (-1)
  refine ⟨Y,hY,fun _ => clip_bound _,(integral_mono_ae
    (hX.sub (hY.memLp _)).integrable_sq (hX.sub hZp).integrable_sq ?_).trans_lt herr⟩
  filter_upwards [hb] with ω hω
  have hd := hl.dist_le_mul (X ω) (P (s.restrict (record U ω)))
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,clip_eq hω] at hd
  change (X ω - clip (P (s.restrict (record U ω))))^2 ≤ (X ω - P (s.restrict (record U ω)))^2
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation
end
