module

public import ONModel3D.StatisticalMechanics.Stiffness.Assembly.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Null.Four
public import ONModel3D.StatisticalMechanics.Stiffness.Planar.Result

/-! At zero magnetization every twist response vanishes, for every number of
components at least two. The stiffness law then needs only the upper bound of
the tilted planes in the ordered phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

theorem response_zero_of_null (hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : IsPhase β ν) {T S : SpinSpace N →L[ℝ] SpinSpace N} (hT : T.adjoint = -T)
    (hS : S.adjoint = -S) : HasResponse β ν T S 0 := by
  rcases hN.eq_or_lt with h | h
  · obtain rfl : N = 2 := PNat.eq h.symm
    exact response_zero_of_two hβ hz hν hT hS
  rcases (show 3 ≤ N.val from h).eq_or_lt with h | h
  · exact response_zero_of_three h.symm hβ hz hν hT hS
  · exact response_zero_of_four h hβ hz hν hT hS

/-- The stiffness law from the plane bound of the ordered phases. -/
theorem stiffness_law_of_plane (hN : 2 ≤ N.val)
    (h : ∀ β : ℝ, 0 < β → 0 < spontaneousMagnetization N β →
      ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsPhase β ν → ∀ e : Spin N,
        magnetization ν = spontaneousMagnetization N β • e.val → HasPlaneBound β ν e) :
    ∃ ρ A : ℝ → ℝ, ContinuousOn ρ (Set.Ioi 0) ∧
      ContinuousOn A {β | 0 < β ∧ 0 < spontaneousMagnetization N β} ∧
      ∀ β, 0 < β → ResponseLaw N β (ρ β) (A β) :=
  stiffness_law_of_inputs hN ⟨h,fun _ hβ hz _ hν _ _ hT hS =>
    response_zero_of_null hN hβ hz hν hT hS⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
