module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
import Mathlib.Tactic.Choose

/-! Select an actual repeated sensor simultaneously for all visited layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open MeasureTheory Filter NonGaussian Critical Reference Meet
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier (Reported)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (ValidStep)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Meet.Weight (actual)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Route A (Word A m)}
    {l g : Filter ℕ} {κ δ : ℝ} {Z : ℕ → Letters A} {w J : ℕ → ℝ}

def Available (l : Filter ℕ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A) : Prop :=
  ∃ ν : ProbabilityMeasure (SpinConfiguration 2), IsFreeBoundaryState betaChi ν ∧
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ T s →
      ∃ (L : ℕ) (P : Recovery.Letter.Sensor A 0 L) (κ δ : ℝ), Reported ν (q s i) P κ δ

theorem available (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ᶠ i in g, ValidStep ν hc r κ δ (Z i) (Z (i+1)))
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g) :
    Available l (actual w J) (layers Z) := by
  let F (s : ℕ) (i : ℤ) := ValidStep ν hc r κ δ (Z (Row.index w J s i)) (Z (Row.index w J s i+1))
  have h₁ : ∀ᶠ s in l, ∀ i, F s i := by
    have h₂ : ∀ s, ¬ (∀ i, F s i) → ∃ i, ¬ F s i := fun _ h => not_forall.mp h
    choose! i hi using h₂
    filter_upwards [(Row.index_limit hw hJ hl i).eventually hd] with s hs
    by_contra hf
    exact hi s hf hs
  refine ⟨ν,hν,?_⟩
  filter_upwards [h₁] with s h i hi
  obtain ⟨L,P,O,hP,_⟩ := h i
  rw [Row.index,ite_eq_left hi] at hP
  exact ⟨L,P,κ,δ,hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
