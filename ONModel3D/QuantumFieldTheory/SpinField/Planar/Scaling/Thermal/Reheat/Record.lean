module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Origin

/-! The mass tests from local observations at the critical and
heated temperatures. The length-window argument uses records at its
inner endpoint. The forest only needs local predictions up to order
twelve. The returning law may first be normalized on its own axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open FirstZero.Orbit (Cycle)
open Collision (DoubleCollision)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M U R : ℝ} {L W : ℕ}

theorem Input.of_records (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist)
    (hf : ∀ᶠ N in atTop, ∃ k > 0, ∃ F ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Dose.Prediction.Local ν (Unit.T ν) N n 12 k (11 / 4) F)
    (hw : Length.Weak.PeakTests J M W) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : Length.Source.Tests 1 U R L) (hL : 4 ≤ L)
    (hret : ∀ P : FieldLaw 2, Length.Return.Origin 1 P →
      fourthCumulant P Length.first (fun _ => plateau) < 0 →
      Length.Return.normalized P ∈ family S → ∀ q : Cycle, Length.Return.Returns P q →
        DoubleCollision (Length.Return.normalized P))
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η, Orbit P (profile P) η →
        Measurements ν u (h.lattice hS) P (secant (quotient e) Z) η) :
    Input ν S p hS := by
  obtain ⟨V, hV, hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner hB
  have hforest : ∀ᶠ N in atTop, Dose.Forest ν (Unit.T ν) N := by
    filter_upwards [hf] with N hh
    obtain ⟨k, hk, F, hF, ht⟩ := hh
    exact Dose.Prediction.forest hν hS hp hs (fun _ he => he) hV
      (eventually_atTop.mpr ⟨2, hv⟩) (Dose.Induction.twelve hν hS hp hs (fun _ he => he)
        hV (eventually_atTop.mpr ⟨2, hv⟩) hk hF ht)
  obtain ⟨hi⟩ := hw.input hJ hM hB
  obtain ⟨c, hc, hden⟩ := hi.density 1
  obtain ⟨F, hF, hroot⟩ := hr.roots hL
  obtain ⟨hm⟩ := hroot.meeting hB hden hc hL hF.le
  refine of_measurements hν hS hp hs hB hforest hi hm
    (Length.noPlateau_of_double hi hm (hi.windowGap hB) ?_) hplane ha hd
  intro P hP hneg q hq
  exact (hP.double_iff hc hden).mp (hret P hP hneg (hP.reheat hS hc hden) q hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
