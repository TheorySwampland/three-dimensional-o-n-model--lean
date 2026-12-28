module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Prefix.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Record

/-! Assembly on one prefix. The finite-dose estimate uses local
predictions through order twelve. One common gap is used throughout
the two harmonic estimates and the heated magnetic orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M U R : ℝ} {L W : ℕ}

theorem Input.of_powers (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist)
    (hf : ∀ᶠ N in atTop, ∃ k > 0, ∃ F ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Dose.Prediction.Local ν (Unit.T ν) N n 12 k (11 / 4) F)
    (hw : Length.Weak.PeakTests J M W) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : Length.Source.Tests 1 U R L) (hL : 4 ≤ L)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
        Length.Return.Powers 1 η C → Orbit P (profile P) η →
          Measurements ν u (h.lattice hS) P (secant (quotient e) Z) η) :
    Input ν S p hS := by
  obtain ⟨V, hV, hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner hB
  have hforest : ∀ᶠ N in atTop, Dose.Forest ν (Unit.T ν) N := by
    filter_upwards [hf] with N hh
    obtain ⟨k, hk, F, hF, ht⟩ := hh
    exact Dose.Prediction.forest hν hS hp hs (fun _ he => he) hV
      (eventually_atTop.mpr ⟨2, hv⟩) (Dose.Induction.twelve hν hS hp hs (fun _ he => he)
        hV (eventually_atTop.mpr ⟨2, hv⟩) hk hF ht)
  obtain ⟨hi, hm, hn, η, C, hη, hη', hC, hg⟩ := Length.data_of_prefix hB hw hJ hM hr hL
  have hC' := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hC'
  have hT := Unit.tendsto_T hν hS hp hs
  refine ⟨hB, hforest, hi, hm, hn, ?_⟩
  intro u Q P h hz hp' _ _
  have ho := (actual hν hS hp hs hB hforest zero_le_one h hz hg.growth hη hc hC').2
  exact Measurements.response hν hS hp h hT hB hz ho hg.growth hc hC' hplane ha
    (hd u Q P h hz hp' η C hη hη' hC hg ho)

theorem Input.of_prefix (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist)
    (hf : ∀ᶠ N in atTop, ∃ k > 0, ∃ F ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Dose.Prediction.Local ν (Unit.T ν) N n 12 k (11 / 4) F)
    (hw : Length.Weak.PeakTests J M W) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : Length.Source.Tests 1 U R L) (hL : 4 ≤ L)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η, Orbit P (profile P) η →
        Measurements ν u (h.lattice hS) P (secant (quotient e) Z) η) :
    Input ν S p hS := by
  refine of_powers hν hS hp hs hB hf hw hJ hM hr hL hplane ha ?_
  exact fun u Q P h hz hn η _ _ _ _ _ ho => hd u Q P h hz hn η ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
