module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Far

/-! The critical inner and outer comparison constants for the actual wall estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : ℕ → Observable} {t N m : ℕ → ℕ}
  {B P : ℝ} {noise : ProbabilityMeasure ℝ}
  {a : ∀ k : ℕ, ℕ → Fin (m k) → Site → SpinSpace 2}

/-- At (s=64t), the usual twist bound provides both annular comparison constants. -/
theorem signed_of_twist (hν : IsFreeBoundaryState betaChi ν) (htwist : Current.BoundedTwist)
    (ht : Tendsto t atTop atTop) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hN : ∀ᶠ i in atTop, 256*(64*t i) < N i ∧ N i ≤ 2*(256*(64*t i)))
    (hX : ∀ᶠ i in atTop, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (t i) : Set Site) ∧
      prediction (X i) (t i) ≤ P)
    (hmatch : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 (64*t i))),
        IsAnnulusLaw 256 (64*t i) π ∧ matchingError 256 (64*t i) π noise (a k i) ≤ δ)
    (hprobe : ∀ k ε, 0 < ε → ∀ᶠ i in atTop, ∀ w : (Fin (m k) → ℝ) → ℝ, Test w 1 →
      |pairing ν (X i) (average 256 (64*t i) noise (a k i) w)| ≤
        B*Cube.l2 ν.toMeasure (average 256 (64*t i) noise (a k i) w)+ε) :
    Signed ν X N B := by
  obtain ⟨C,hC,hNear⟩ := near_control htwist
  obtain ⟨D,hD,hFar⟩ := outer_control hν htwist
  have ht₁ := ht.eventually (eventually_ge_atTop 1)
  refine signed (s := fun i => 64*t i) hν hB hC.le hD.le hP ?_ ?_ hX hmatch hprobe
  · filter_upwards [ht₁,hN] with i hti hi
    exact ⟨by omega,by omega,hi⟩
  · filter_upwards [ht₁,ht.eventually hNear] with i hti hnear
    exact ⟨hnear 256 (by decide),hFar _ (by omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
