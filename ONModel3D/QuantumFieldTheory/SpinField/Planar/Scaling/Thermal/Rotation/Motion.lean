module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMoment

/-! All mixed moments of a field in a mass window are continuous in the
Schwartz tests and invariant under simultaneous translations. The lattice
translation approximating a given vector may change in each row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation OrderedPhase
open scoped Topology

variable {D : ℝ} {P : FieldLaw 2} {b : ℕ → Band} {u : ℕ → ℕ} {n : ℕ}

/-- Fixed-test convergence extends to tests moving with the field. -/
theorem moment_moving (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P)
    {f : ℕ → Fin n → SpinTest 2} {g : Fin n → SpinTest 2} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => mixedMoment (row (b j) (u j)) (f j)) atTop (𝓝 (mixedMoment P g)) := by
  obtain ⟨B, hB, hz, hb⟩ := moment_bound n
  have ht : Tendsto (fun j => B (f j) g) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hz] using ((hB g).tendsto g).comp hf
  have hd : Tendsto (fun j => mixedMoment (row (b j) (u j)) (f j) -
      mixedMoment (row (b j) (u j)) g) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => hb (b j) (u j) (f j) g) ht
  simpa only [zero_add, sub_add_cancel] using hd.add (hl.2 n g).2.2

theorem InWindow.moment_continuous (h : InWindow D P) (n : ℕ) :
    Continuous (fun f : Fin n → SpinTest 2 => mixedMoment P f) := by
  obtain ⟨b, u, _, _, hl⟩ := h
  obtain ⟨B, hB, hz, hb⟩ := moment_bound n
  refine continuous_iff_continuousAt.mpr fun g => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun f => B f g) (fun _ => norm_nonneg _) (fun f => ?_) ?_
  · exact le_of_tendsto' (((hl.2 n f).2.2.sub (hl.2 n g).2.2).norm)
      (fun j => hb (b j) (u j) f g)
  · simpa only [hz] using (hB g).tendsto g

theorem InWindow.moment_shift (h : InWindow D P) (x : Point 2) (f : Fin n → SpinTest 2) :
    mixedMoment P (fun i => spatialShift x (f i)) = mixedMoment P f := by
  obtain ⟨b, u, hu, _, hl⟩ := h
  obtain ⟨a, ha⟩ := exists_tendsto_samplePoint (grows hu) x
  have ht := moment_moving hl
    (f := fun j i => spatialShift (samplePoint (scale (u j)) (a j)) (f i))
    (g := fun i => spatialShift x (f i))
    (tendsto_pi_nhds.mpr fun i => ((continuous_spatialShift (f i)).tendsto x).comp ha)
  refine tendsto_nhds_unique_of_eventuallyEq ht (hl.2 n f).2.2 (.of_forall fun j => ?_)
  have he : row (b j) (u j) = (XY.freeState (b j)).map
      (fun σ => multiplier (b j) (u j) • fluctuation 0 (scale (u j)) σ) := rfl
  dsimp only
  rw [he, mixedMoment_smul_fluctuation, mixedMoment_smul_fluctuation,
    mixedMoment_shift_sample (input (b j)).reflected.stationary]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
