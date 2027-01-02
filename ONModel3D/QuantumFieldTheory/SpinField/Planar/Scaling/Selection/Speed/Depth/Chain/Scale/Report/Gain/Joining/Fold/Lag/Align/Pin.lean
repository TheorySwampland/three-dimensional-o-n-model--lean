module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Equation

/-! The detector reads the measured position through every fixed degree. At the central visit the chosen coordinate is the identity, and at the next visit it is exactly the recentered drift to this order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align

open Filter Finset Module Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open Selection.Path Selection.Path.Series
open scoped Topology Ring Classical

variable {A X ι : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι]
    {g l : Filter ℕ} {m : ℕ} {K : Channel m A} {q : Letters A}
    {Z : ℕ → ℤ → Letters A} {b : Module.Basis ι ℝ X} {D : Detector A X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {Z₀ : ∀ s i, Reading.Sample (Test.tests A) (Z s i)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {w J : ℕ → ℝ}
    {D' : Detector A X}

open Meet.Weight (actual)

local notation "B₀" => (Test.tests A)
local notation "M" => Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders B₀) D
local notation "H" => Row.rows w J (measured_rows G)
local notation "t" => Row.base Z₀ H D'
local notation "V" => Meet.Posterior.Base.drift t M R

variable (ha : Ray.Aligned g Z b D p G) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hx : Label.Exact g (actual w J) (Row.base Z₀ (Row.rows w J (measured_rows G)) D') R)
    (hr : Compare.Response g (actual w J) (Row.base Z₀ (Row.rows w J (measured_rows G)) D')
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)
include ha hw hJ hx hr

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem position (i : ℤ) (n : ℕ) :
    ∀ᶠ s in g, Through n ((M).compFormalMultilinearSeries (Kernel.functional (layer (R s)) i))
      (Actual.Window.direction R (fun _ => i) s) := by
  have h₀ := (Contact.room hw hJ.nonneg hJ.room).interior
  have h₁ := Actual.Window.column hx hr hw h₀ (Position.fixed hw i)
  have h₂ := (Row.index_limit hw hJ le_rfl (fun _ => i)).eventually (calibrated ha n)
  filter_upwards [h₁,h₂] with s hs ht
  change Kernel.functional (layer (R s)) i = (H s i).terms.comp
    (Actual.Window.direction R (fun _ => i) s) at hs
  rw [hs,← Series.linear_comp]
  let T := Actual.Window.direction R (fun _ => i) s
  have he := ht.comp (Through.refl n T)
  rw [Through.id (Actual.Window.direction_zero hr.zero _ _)] at he
  exact he

theorem central (n : ℕ) :
    ∀ᶠ s in g, Through n (Actual.Window.direction R (fun _ => 0) s)
      (FormalMultilinearSeries.id ℝ X 0) := by
  have h₀ := eventual_through
    (P := fun s => (M).compFormalMultilinearSeries (Kernel.functional (layer (R s)) 0))
    (Q := fun _ => FormalMultilinearSeries.id ℝ X 0) hr.pin n
  filter_upwards [position ha hw hJ hx hr 0 n,h₀] with s hs ht
  exact hs.symm.trans ht

theorem successor (n : ℕ) :
    ∀ᶠ s in g, Through n (Move.renewal V s) (Actual.Window.direction R (fun _ => 1) s) := by
  filter_upwards [position ha hw hJ hx hr 0 n,position ha hw hJ hx hr 1 n,
    central ha hw hJ hx hr n] with s h₀ h₁ he
  have hp := h₀.trans he
  intro k hk
  cases k with
  | zero => rw [Move.renewal_zero,Actual.Window.direction_zero hr.zero]
  | succ k =>
    ext1 x
    have hpin : M (R s (k+1) x 0).2 =
        FormalMultilinearSeries.id ℝ X 0 (k+1) x :=
      congrArg (fun L => L x) (hp _ hk)
    have hnext : M (R s (k+1) x 1).2 =
        Actual.Window.direction R (fun _ => 1) s (k+1) x :=
      congrArg (fun L => L x) (h₁ _ hk)
    simp only [Move.renewal,Pi.add_apply,FormalMultilinearSeries.add_apply,_root_.add_apply,
      Selection.Path.centered,ite_eq_right (Nat.succ_ne_zero _),Base.drift,Pi.sub_apply,
      FormalMultilinearSeries.sub_apply,_root_.sub_apply,Base.column,
      constFormalMultilinearSeries_apply_succ,zero_add]
    change FormalMultilinearSeries.id ℝ X 0 (k+1) x +
      (M (R s (k+1) x 1).2 - M (R s (k+1) x 0).2) = _
    rw [hpin,hnext,add_comm,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align
end
