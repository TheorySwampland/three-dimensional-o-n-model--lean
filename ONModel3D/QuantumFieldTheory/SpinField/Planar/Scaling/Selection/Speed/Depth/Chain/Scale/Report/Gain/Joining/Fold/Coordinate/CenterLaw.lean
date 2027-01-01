module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the center of a physical panel the lifted real evaluation is
exactly the cropped constant jet paired with the full row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open PowerSeries WordJet
open Marginal
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N s : ℕ} {D : Detector A X} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

open Chain.Scale.Report (layers)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι]
    {l g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {S : ℕ → ℕ}
    {κ : ℝ} {p : ℕ → ℤ → Letters A} {u : Letters A}
    {b : Module.Basis ι ℝ X} {e : Letter.Pattern A → MvPowerSeries ι ℝ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}
    {d : ℕ} {K : Channel d A}
    (h : Linked l w m K u κ D p (layers Z))

local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)

open Meet.Weight (actual)
variable {a : ℕ → ℝ}

open Recovery.Letter (Word)
variable {q : ℕ → ℕ → Letters A} {κ' : ℝ} {hκ : 0 < κ'}
    {hq : ∀ s j, Lower (q s j) κ'} {R₀ : ℕ → ℕ} {F : Jet.Laws A X S}

omit [Nonempty A] [FiniteDimensional ℝ X] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem center_law {z : Letters A} (hz : ∀ s w, 0 < entries z s w)
    (hκ : 0 < κ') (hq : ∀ s j, Lower (q s j) κ')
    (he : q s (R₀ s) = z)
    (hn : N ≤ S s) (f : Reverse.Test A N) (x : X) :
    panel hz (Jet.row R₀ F s) hn f x =
      Advance.panel_read hκ hq F s x (R₀ s) hn (fun y => PowerSeries.C (f y)) := by
  subst z
  rfl

omit [Fintype A] [FiniteDimensional ℝ X] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [BorelSpace A] in
theorem middle (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hm : ∀ᶠ s in g, q s (R₀ s) = layers Z s 0) (hp : PositiveScale l a) (B : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ actual w J s →
      q (move i s) (R₀ (move i s)) = layers Z s i := by
  refine Field.select hp B ?_
  intro i
  filter_upwards [(Row.index_limit hw hJ hl i.val).eventually hm] with s hs hi
  rw [Row.index,ite_eq_left hi] at hs
  simpa only [layers,move,add_zero,Int.toNat_natCast] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
