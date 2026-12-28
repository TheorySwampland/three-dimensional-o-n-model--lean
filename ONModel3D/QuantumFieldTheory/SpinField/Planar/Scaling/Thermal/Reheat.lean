module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! The heated field in the critical probe unit. All its subsequent
magnifications use the two-point profile of this same field. The
temperature exponent can vary with the critical cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {η c C : ℝ}

/-- Nondegeneracy and both uniform powers on the entire orbit, in
the physical thermal unit. No rigidity of critical laws is needed. -/
theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist) (hf : ∀ᶠ M in atTop, Dose.Forest ν (Unit.T ν) M)
    (hq : 0 ≤ q) (h : HeatedLimit ν S p (Unit.T ν) q u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) q) atTop (𝓝 0))
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    IsNondegenerate P ∧ Orbit P (profile P) η := by
  have hT := Unit.tendsto_T hν hS hp hs
  obtain ⟨e, he, hr⟩ := hs.ratio h.strict h.critical
  change e < 11 / 4 at he
  obtain ⟨K, hK, hk⟩ := Stress.Fixed.Construction.WallGate.cost_inner hB
  have ha := Dose.oneArm_of_cost hν hK (eventually_atTop.mpr ⟨2, hk⟩)
  obtain ⟨a, ha', hw⟩ := Dose.short_window hν hT h.strict.tendsto_atTop
    (by linarith only [he] : 0 < 3 - e) hr ha hf hq
  have han : Anchor ν S p (Unit.T ν) q u h.pos :=
    hg.anchor hη hc hν hS hp hT hq h.strict.tendsto_atTop hz (zero_lt_one.trans ha')
      (by norm_num : (0 : ℝ) < 1 / 2) (hw.mono fun _ hi => hi q ⟨hq, le_rfl⟩)
  have hl := axis_limit hν hS hp h hT hq
  have hstr := hl.strict han hT hq h.strict.tendsto_atTop hz hg hη hc hC
  exact ⟨nondegenerate hS h hT hq han, orbit_of_limit hS h hT hq hz hl hstr hg hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
