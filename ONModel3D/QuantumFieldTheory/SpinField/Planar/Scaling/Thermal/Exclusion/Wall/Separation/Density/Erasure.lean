module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.PlaneErasure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Half

/-! The same lower mode tests work for every plane decision.
The plane approximation takes place after multiplying by the score,
whereas the upper estimate is uniform in the exterior reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Stiffness.Markov (upper lower)
open Detection.Mixing (RegularHeat)
open Detection.Positive.Transfer (plane)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Delete.Exterior (Motion)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {h : Realizes ν S p u Q} {D : ι → Set Site}
    {I : Type*} {t s : ℝ} {g : Sheet h l j t I} {P : ι → Pair}
    {R : Selection.Threshold.Fiber} [CompleteSpace R.E]
    {C : Detection.Positive.Cross.Frame R l} {T : Motion R}
    {A : (ι → Reading) → Prop}

/-- Test individual lower modes instead of arbitrary strong plane
predictions. The upper and lower points need not have the same height. -/
theorem discard (hS : IsRawField S) (hg : g.On (fun _ => lower 2 0))
    {c : ℝ} (hc : 0 < c) (hm : ∀ᶠ i in l, c ≤ ((fieldMeasure (P i)).mass : ℝ))
    (hs : ∀ᶠ i in l, D i ⊆ upper 2 0 ∧ DependsOn (P i).X (upper 2 0) ∧
      DependsOn (P i).Y (lower 2 0))
    (hu : UniformSecond l (fun i => ⇑(P i).X))
    (hy : ∀ F : Decision I, ∃ y, Represents C (fun i τ => (P i).Y τ * g.score F i τ) y)
    (hr : RegularHeat R) (hp : 0 < s) (hd : Modes C T s A)
    (hz : ∀ Z, A Z →
      (∀ᶠ i in l, (∃ B, TestBound (Z i) B) ∧ DependsOn (Z i) (lower 2 0)) ∧
      ∀ W : ι → Reading, (∀ i, Measurable (W i)) → (∀ i σ, |W i σ| ≤ 1) →
        (∀ᶠ i in l, DependsOn (W i) (D i)) → WeakZero h l j W →
        Tendsto (fun i => ∫ σ, ((P i).X σ * W i σ) * Z i σ ∂vacuum) l (𝓝 0)) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  refine Discards.of_plane (A := fun _ => upper 2 0) (H := fun _ => plane 0)
    hS hg hc hm (.of_forall fun _ => ⟨reset_upper 2 0,fun _ hx => le_antisymm hx.1 hx.2⟩)
    hs ?_ ?_
  · intro W hw
    obtain ⟨B,_,hb⟩ := hu
    exact ⟨B,(hb.and hw).mono fun i hi => (hi.1 _ hi.2.1).2⟩
  intro F ε hε
  obtain ⟨y,hy'⟩ := hy F
  obtain ⟨r,Z,he,hz'⟩ := hy'.approximate hr hp hd ε hε
  exact ⟨r,Z,he,fun k => hz _ (hz' k)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
