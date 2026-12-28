module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dipole

/-! Angular observations on normalized laws, a channel expansion
at the actual endpoint dimensions and local dipole tests on the
heated realization imply the mass input with no further return test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M U R : ℝ} {L W : ℕ}

theorem Input.of_dipoles (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist)
    (hf : ∀ᶠ N in atTop, ∃ k > 0, ∃ F ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Dose.Prediction.Local ν (Unit.T ν) N n 12 k (11 / 4) F)
    (hw : Length.Weak.PeakTests J M W) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : Length.Source.Tests 1 U R L) (hL : 4 ≤ L)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (ht : AngularTests S (secant (quotient e) Z))
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
        Length.Return.Powers 1 η C → ∀ ho : Orbit P (profile P) η,
          ChannelTests (h.lattice hS) P η ∧
          ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
            Heat.DipoleTests h hν hS hp (Unit.tendsto_T hν hS hp hs) zero_lt_one
              ho.strict.relative d) :
    Input ν S p hS := by
  refine of_powers hν hS hp hs hB hf hw hJ hM hr hL hplane ha ?_
  intro u Q P h hz hn η C hη hη' hC hg ho
  obtain ⟨hch, htest⟩ := hd u Q P h hz hn η C hη hη' hC hg ho
  have hC' := zero_lt_one.trans_le hC
  exact Measurements.of_dipoles hν hS hp h (Unit.tendsto_T hν hS hp hs) hz ho
    hg.growth (inv_pos.mpr hC') hC' ht hch htest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
