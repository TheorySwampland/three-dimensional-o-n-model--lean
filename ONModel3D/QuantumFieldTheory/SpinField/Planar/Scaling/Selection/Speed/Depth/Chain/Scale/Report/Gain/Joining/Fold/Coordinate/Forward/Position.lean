module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Transition

/-! Read the exact base law and all positive orders at a moving position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Overlap (pushTest)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N k s : ℕ} {K : Channel (width m) A} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

open Meet.Weight (actual)
open Shift.Scale (radius)
open Center (contraction)
variable [FiniteDimensional ℝ X]
    {a w J : ℕ → ℝ} {l : Filter ℕ} {j S R₀ : ℕ → ℕ}
    {F : Jet.Laws A X S} {D : Detector A X} {hc : Mixing.Interior K}

open Chain.Scale.Report (layers)
variable [MeasurableSpace A] [BorelSpace A]
    {Z : ℕ → Letters A} {Q : ∀ s i, Reading.Sample (Test.tests A) (layers Z s i)}

local notation "H" => measured_rows (Jet.row R₀ F)
local notation "t₀" => Row.base Q (Row.rows w J H) (D.pull K)
local notation "U" => Meet.Detection.Cylinders.words (Reading.Tests.cylinders (Test.tests A)) t₀ R

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem position (ha : PositiveScale l a)
    (hr : Compare.Response l (actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t₀ R)
    (i : Position l a)
    (hn : ∀ᶠ s in l, move (i.val s+1) s = move (i.val s) s+1)
    (hz : ∀ᶠ s in l, K.push (layers Z s (i.val s)) = layers Z s (i.val s+1))
    (hp : paired l a (fun s => move (i.val s) s) hc D R₀ F) (k B M : ℕ) :
    ∀ᶠ s in l, (i.val s).natAbs ≤ actual w J s → (i.val s+1).natAbs ≤ actual w J s →
      (i.val s+2).natAbs ≤ actual w J s →
      ∀ x : X, ‖x‖ ≤ 1 →
        Word.Survey.Advances K (U (i.val s)) (U (i.val s+1)) s x k (radius a B s) (a s^M) := by
  have he := (eventually_all_finset (range k)).mpr
    (fun d _ => directional ha hr.growth i hp (d+1) B M (Nat.succ_pos _))
  filter_upwards [two_columns hx hr ha i,he,hn,hz,ha.pos] with s hs he hn hz hpos hi hj hk x hX
  obtain ⟨h₁,h₂⟩ := hs hi hj hk
  simp only [Row.rows,Row.index,ite_eq_left hi,ite_eq_left hj,hn] at h₁ h₂
  intro d hd T hT f hf
  cases d with
  | zero =>
    rw [constant (hr.zero s) hz,abs_zero]
    exact pow_nonneg hpos.le _
  | succ d =>
    rw [evaluate _ _ _ _ _ x hc hT f,h₁,h₂]
    exact he d (mem_range.mpr hd) x hX _ (fun y => hf _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
