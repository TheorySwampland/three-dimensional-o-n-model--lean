module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Sight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole

/-! Evaluate the translated test. Its two physical laws are
invariant, while the calibrated series has a controlled defect. -/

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


omit [Nonempty A] [FiniteDimensional ℝ X] in
include h hs in
theorem covered (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hl : l ≤ g) (hc : J ≤ fun s => (Integrability.cap S s:ℝ)) :
    ∀ᶠ s in l, M s ≤ S (move (i.val s) s) := by
  have h₁ := Weight.separation hw hJ.nonneg hJ.room
  have h₂ := h.length.trans ((h₁.1.trans h₁.2.1).isBigO.mono hl)
  have hu := Integrability.broad_index hw hJ hc hl h.positive h₂ hs.large
  filter_upwards [hu,(Row.interior hw hJ hl h.positive h.length).inside h.positive i] with s hu hi
  have he := hu (i.val s)
  rwa [Row.index,ite_eq_left hi] at he

omit [FiniteDimensional ℝ X] in
theorem homogeneous {s : ℕ} (hp : Homogeneous (p s (i.val s)))
    (hq : Homogeneous (layers Z s (i.val s))) :
    evaluate (M s) (hs.view s) (h.change s (i.val s)) =
      evaluate (L s) (f s) (h.change s (i.val s)) := by
  have H {q : Letters A} (hp : ∀ S x, 0 < entries q S x) (hh : Homogeneous q) :
      (Test.sample q hp).law ((Test.tests A).expand (box (M s)) (hs.view s)) =
      (Test.sample q hp).law ((Test.tests A).expand (box (L s)) (f s)) := by
    rw [← Update.Clip.average_sample,← Update.Clip.average_sample]
    exact mean_place _ hh _ _
  exact congrArg₂ (· - ·) (H (positive (h.target.floor _ _) h.lower) hp)
    (H (positive (h.source.floor _ _) h.lower) hq)

omit [BorelSpace A] in
theorem applied (s k : ℕ) (h₁ : L s ≤ S (j s))
    (hg : ∀ d < k, Ray.unit (G (j s) d) ∧ Ray.graded (d+1) (G (j s) d)) :
    jet (functional U j L f) k gapᵢ s =
      (∑ d ∈ Finset.range k, G (j s) d (gapᵢ s)) (Reverse.lift h₁ (f s)) := by
  rw [Window.functional,observe_jet,jet,measured_rows,Ray.polynomial _ _ k hg]
  change Reverse.extend _ ((Test.tests A).expand (box (L s)) (f s)) = _
  rw [Reverse.extend_apply,Reverse.crop_local h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
