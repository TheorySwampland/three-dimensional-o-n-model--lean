module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Available
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Wide
import Mathlib.Tactic.Choose

/-! Use the same physical threshold for the exterior estimates at every formal order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open MeasureTheory Filter NonGaussian Critical Reference Meet
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier (Reported)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (ValidStep)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Meet.Weight (actual)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {l g : Filter ℕ} {κ δ c C ε : ℝ} {Z : ℕ → Letters A} {w J : ℕ → ℝ}

theorem screen {q : Letters A} (hq : ∀ S y, 0 < entries q S y)
    (h : Exterior.Wide ν δ c C) (he : ε ≤ δ)
    {P : Recovery.Letter.Sensor A 0 N} (hp : Reported ν q P κ ε) :
    Screen q hq c C := by
  intro n M hn hm v hv h₀
  unfold Exterior.Wide at h
  exact h (m := 2*n+1) (n := 4*n-1) hp he (captures hv hn)
    (by omega) (by omega) (by omega) h₀

variable [Nonempty A] {r : Route A (Word A m)}

theorem screened (hq : ∀ s i S y, 0 < entries (layers Z s i) S y)
    (h : Exterior.Wide ν δ c C) (hc₀ : 0 < c) (hC : 0 < C) (he : ε ≤ δ)
    (hd : ∀ᶠ i in g, ValidStep ν hc r κ ε (Z i) (Z (i+1)))
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g) :
    Screened l (actual w J) (layers Z) hq := by
  let F (s : ℕ) (i : ℤ) := ValidStep ν hc r κ ε (Z (Row.index w J s i)) (Z (Row.index w J s i+1))
  have h₁ : ∀ᶠ s in l, ∀ i, F s i := by
    have h₂ : ∀ s, ¬ (∀ i, F s i) → ∃ i, ¬ F s i := fun _ h => not_forall.mp h
    choose! i hi using h₂
    filter_upwards [(Row.index_limit hw hJ hl i).eventually hd] with s hs
    by_contra hf
    exact hi s hf hs
  refine ⟨c,hc₀,C,hC,?_⟩
  filter_upwards [h₁] with s h' i hi
  obtain ⟨L,P,O,hP,_⟩ := h' i
  rw [Row.index,ite_eq_left hi] at hP
  exact screen (hq s i) h he hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
