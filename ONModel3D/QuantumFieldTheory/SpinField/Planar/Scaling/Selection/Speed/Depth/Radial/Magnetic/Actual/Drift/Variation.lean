module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Select

/-! Uniform total variation on small panels at every
exponentially bounded translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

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
    {Z : ℕ → Letters A} (h : Linked l w m K u κ D p (Chain.Scale.Report.layers Z))


open Window
open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "α" => size D p (layers Z) w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


open Residual (unitScale)
open Translate (place)
local notation "τ" => StatisticalMechanics.move

variable {B : ℕ} {L M : ℕ → ℕ} {v : ℕ → Site} {f : ∀ s, Reverse.Test A (L s)}
    (i : Position l (size D p (layers Z) w m)) (hs : Sight l (size D p (layers Z) w m) B L M v f)

local notation "j" => fun s => move (i.val s) s
local notation "y" => fun s => gap D p (layers Z) s 0
local notation "gapᵢ" => fun s => gap D p (layers Z) s (i.val s)
local notation "U" => measured_rows G

local notation "loc" => Offset.Located (Offset.sections l w J)
  (fun k => Offset.length α (Offset.base k)) (fun k => Z (Offset.row k))
  (S := fun k => S (Offset.row k)) (fun k => G (Offset.row k))


open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)

def Variation (l : Filter ℕ) (a : ℕ → ℝ) (D : Detector A X)
    (p z : ℕ → ℤ → Letters A) (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ B N : ℕ, ∀ᶠ n in atTop, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → ∀ M : ℕ, (M:ℝ) ≤ window a s^B →
    ∀ v ∈ box ⌊Real.exp (B*window a s)⌋₊,
    ∀ S ⊆ τ v (box M), ∀ f : (↥S → A) → ℝ, (∀ w, |f w| ≤ 1) →
    |∑ w, f w * deviation D p z W n s i S w| ≤ a s^N

set_option maxHeartbeats 1600000 in
theorem variation (ha : Ray.Aligned g (layers Z) b D e G)
    (hf : Ray.Fits h G) (hd : Fixed l α D p (layers Z) G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hc : J ≤ fun s => (Integrability.cap S s:ℝ)) (hu : loc)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) :
    Variation l α D p (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro B N
  filter_upwards [local_error h ha hf hd hw hJ hl hc hu hr hx (N+1)] with n hn
  let Good (s : ℕ) (i : ℤ) (M : ℕ) (v : Site) (f : Reverse.Test A M) :=
    ∀ hv : τ v (box M) ⊆ box (distance α B s + M),
      |evaluate (distance α B s + M) (place hv f)
        (h.change s i - (jet R n y s i).2)| ≤ α s^N
  have he := select (A := A) («P» := Good) h.positive B (fun i L v f H ht => by
    filter_upwards [consume h.positive (hn i ht)] with s hs hv
    exact hs)
  filter_upwards [he] with s hs i hi M hm v hv S hS f hf
  let h₀ := move_inside (m := distance α B s) (n := M) hv le_rfl
  let a : ↥S → ↥(box M) := fun w => (StatisticalMechanics.moveIndex v (box M)).symm
    ⟨w.val,hS w.property⟩
  let g : Reverse.Test A M := fun u => f (u ∘ a)
  have hg : f ∘ project (hS.trans h₀) = place h₀ g := by
    funext u
    exact congrArg f (funext fun w => congrArg u (Subtype.ext (congrArg Subtype.val
      ((StatisticalMechanics.moveIndex v (box M)).apply_symm_apply ⟨w.val,hS w.property⟩)).symm))
  rw [test_error h n s i (hS.trans h₀),hg]
  exact hs i hi M hm v hv g (fun _ => hf _) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
