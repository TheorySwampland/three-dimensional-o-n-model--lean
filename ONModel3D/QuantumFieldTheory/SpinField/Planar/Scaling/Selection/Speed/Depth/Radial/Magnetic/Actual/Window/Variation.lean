module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Entries
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray

/-! Total-variation error on every slowly growing local cube
inside a fixed logarithmic visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    (h : Linked l w m K u κ D p z)

local notation "a" => size D p z w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "P" => Test.samples h.lower h.target.floor
local notation "t" => Row.base Q (Row.rows w J F) (D.pull K)
local notation "y" => fun s => gap D p z s 0
variable {L : ℕ → ℕ} {f : ∀ s, (↥(box (L s)) → A) → ℝ}

def Variation (l : Filter ℕ) (α : ℕ → ℝ) (D : Detector A X)
    (p z : ℕ → ℤ → Letters A) (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ B N : ℕ, ∀ᶠ n in atTop, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window α s → ∀ M : ℕ, (M:ℝ) ≤ window α s^B →
    ∀ S ⊆ box M, ∀ f : (↥S → A) → ℝ, (∀ x, |f x| ≤ 1) →
    |∑ x, f x * deviation D p z W n s i S x| ≤ α s^N

theorem variation (hF : Prices g F) (hw : PositiveScale g w)
    (hJ : Depth.Common g w J) (hl : l ≤ g)
    (he : Row.Estimates l a F (gap D p z) h.change)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) :
    Variation l a D p z ((Test.tests A).cylinders.words t R) := by
  intro B N
  filter_upwards [local_error h hF hw hJ hl he hr hx (N+1)] with n hn
  let Good := fun s i M (f : (↥(box M) → A) → ℝ) =>
    |evaluate M f (h.change s i - (jet R n y s i).2)| ≤ a s^N
  have hu := uniform («P» := Good) h.positive
    (fun i _ hL f hf => consume h.positive (hn i hL f hf)) B
  filter_upwards [hu] with s hs i hi M hM S hS f hf
  rw [test_error h n s i hS]
  exact hs i hi M hM _ (fun x => hf (project hS x))

variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

theorem physical (ha : Ray.Aligned g z b D e G) (hf : Ray.Fits h G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) (Row.base Q
      (Row.rows w J (measured_rows G)) (D.pull K)) (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) (Row.base Q
      (Row.rows w J (measured_rows G)) (D.pull K)) R) :
    Variation l a D p z ((Test.tests A).cylinders.words (Row.base Q
      (Row.rows w J (measured_rows G)) (D.pull K)) R) :=
  variation h (prices (directions X) ha.priced) hw hJ hl (ha.expansion h hw hJ hl hf) hr hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
