module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Angle
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Polar

/-! Lebesgue measure on all time readings becomes a product of
radial measures and independent uniform phase increments. The inverse
picks the usual argument at zero, which is immaterial for these measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

instance radii_sigmaFinite (m : ℕ) : SigmaFinite (radii m) := by
  unfold radii
  infer_instance

theorem radii_pos (m : ℕ) : ∀ᵐ T ∂radii m, ∀ j, 0 < T j :=
  ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin m => Normal.radial) j).ae Normal.radial_pos

theorem continuous_phase : Continuous (phase (m := m)) :=
  continuous_pi fun _ => continuous_finsetProd _ fun i _ => continuous_apply i

theorem continuous_points : Continuous (Function.uncurry (points (m := m))) :=
  continuous_pi fun i => (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
    (continuous_subtypeVal.comp ((continuous_apply i).comp (continuous_phase.comp continuous_snd)))

theorem points_preserving (m : ℕ) :
    MeasurePreserving (Function.uncurry points) ((radii m).prod (XY.product (Fin m))) volume := by
  have h₁ := (MeasurePreserving.id (radii m)).prod (phase_preserving m)
  have h₂ := measurePreserving_arrowProdEquivProdArrow ℝ Circle (Fin m)
    (fun _ => Normal.radial) (fun _ => XY.uniform)
  have h₃ := measurePreserving_pi (fun _ : Fin m => Normal.radial.prod XY.uniform)
    (fun _ => volume) (fun _ => Normal.polar_preserving)
  exact h₃.comp ((h₂.symm _).comp h₁)

def unphase (u : Fin m → Circle) (j : Fin m) : Circle := u j / prev u j

theorem unphase_phase (ω : Fin m → Circle) : unphase (phase ω) = ω := by
  funext j
  rw [unphase, phase_eq, mul_div_cancel_left]

theorem phase_unphase (u : Fin m → Circle) : phase (unphase u) = u := by
  have ht (n : ℕ) (j : Fin m) (hj : j.val = n) : phase (unphase u) j = u j := by
    rw [phase_eq, unphase]
    suffices h : prev (phase (unphase u)) j = prev u j by rw [h, mul_div_cancel]
    induction n generalizing j with
    | zero => simp [prev, hj]
    | succ n ih =>
      have hs : j.val ≠ 0 := by omega
      rw [prev, prev, dite_eq_right hs, dite_eq_right hs, phase_eq, unphase,
        ih _ (by simp [hj]), mul_div_cancel]
  exact funext fun j => ht j.val j rfl

def parts (z : Fin m → ℂ) :=
  ((fun j => ‖z j‖), unphase (fun j => (Normal.parts (z j)).2))

theorem measurable_parts : Measurable (parts (m := m)) := by
  have hu : Continuous (unphase (m := m)) :=
    continuous_pi fun i => (continuous_apply i).div' (continuous_prev i)
  have hn : Measurable (fun z : Fin m → ℂ => fun j => ‖z j‖) :=
    .of_eval fun i => (measurable_pi_apply i).norm
  exact hn.prodMk
    (hu.measurable.comp (Measurable.of_eval fun i =>
      (Normal.measurable_parts.comp (measurable_pi_apply i)).snd))

theorem points_parts (z : Fin m → ℂ) : points (parts z).1 (parts z).2 = z := by
  funext j
  simp only [parts, points, phase_unphase]
  exact Normal.polar_parts (z j)

theorem parts_points {T : Fin m → ℝ} (hT : ∀ j, 0 < T j) (ω : Fin m → Circle) :
    parts (points T ω) = (T,ω) := by
  have he (j : Fin m) : Normal.parts (points T ω j) = (T j, phase ω j) :=
    Normal.parts_polar (T j, phase ω j) (hT j)
  unfold parts
  simp only [he, norm_points, abs_of_pos (hT _), unphase_phase]

theorem parts_preserving (m : ℕ) :
    MeasurePreserving parts volume ((radii m).prod (XY.product (Fin m))) := by
  refine ⟨measurable_parts, ?_⟩
  have he : parts ∘ Function.uncurry points =ᵐ[(radii m).prod (XY.product (Fin m))] id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (radii_pos m)] with v hv
    exact parts_points hv _
  rw [← (points_preserving m).map_eq, Measure.map_map measurable_parts continuous_points.measurable,
    Measure.map_congr he, Measure.map_id]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
