module

public import ONModel3D.StatisticalMechanics.Stiffness.Null.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Result

/-! Rigidity under rotations and the zero-field transverse spin amplitude. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory

/-- In an ordered phase the response of a plane times the transverse amplitude
is at most the squared length of the mean inside the plane. -/
theorem hasPlaneBound {N : ℕ+} (hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : IsPhase β ν) {e : Spin N}
    (he : magnetization ν = spontaneousMagnetization N β • e.val) : HasPlaneBound β ν e :=
  Pair.hasPlaneBound_of_inputs hN hβ hm hν he (Strip.hasBalance hβ hν)

/-- Stiffness is continuous at all positive inverse temperatures and vanishes
exactly where the spontaneous magnetization does. On the ordered set its product
with the continuous transverse amplitude is the squared magnetization. -/
theorem stiffness_law (N : ℕ+) (hN : 2 ≤ N.val) :
    ∃ ρ A : ℝ → ℝ, ContinuousOn ρ (Set.Ioi 0) ∧
      ContinuousOn A {β | 0 < β ∧ 0 < spontaneousMagnetization N β} ∧
      ∀ β : ℝ, 0 < β → ResponseLaw N β (ρ β) (A β) :=
  stiffness_law_of_plane hN fun _ hβ hm _ hν _ he => hasPlaneBound hN hβ hm hν he

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
