module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact column identity holds throughout the admitted part
of the window. Every shifted prediction row is graded on the same
visit, independently of the test and the input vector. -/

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

def Matches (a : ℕ → ℝ) (n : ℕ → ℕ) (κ : ℝ) (hκ : 0 < κ)
    (z : ℕ → ℤ → Letters A) (hz : ∀ s i, Lower (z s i) κ)
    (l : Filter ℕ) (T : Base ℕ X (Test.Dual A))
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A)))
    (G : ∀ i, ℕ → X → Reverse.Row A (S i)) :=
  ∀ k B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    i.natAbs ≤ n s → (i+1).natAbs ≤ n s →
    ∀ {N}, ∀ hn : N ≤ S (move i s), ∀ f : Reverse.Test A N, ∀ x : X,
      Grade.linked k (reading ((Test.tests A).cylinders.words T R i) s x f,
        fun τ => panel (positive (hz s i) hκ) (G (move i s)) hn f
          (curve k (Window.direction R (fun _ => i) s) x τ))

set_option maxHeartbeats 1200000 in
theorem physical (ha : Ray.Aligned g (layers Z) b D e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t R) (hp : PositiveScale l a) :
    Matches a (actual w J) κ h.lower (layers Z) h.source.floor l t R G := by
  intro k B
  have he := (eventually_all_finset (range k)).mpr
    (fun j _ => (ha.priced.unit j).and (ha.graded j))
  refine Field.select hp B ?_
  intro i
  filter_upwards [(Row.index_limit hw hJ hl i.val).eventually he,Integrability.edge hx hr i]
    with s hg hc hi hi' N hs f x
  have ht := hc hi hi'
  rw [Row.rows,Row.index,ite_eq_left hi] at ht
  rw [Row.index,ite_eq_left hi] at hg
  exact lift (T := t) (R := R) (s := s) (i := i.val s)
    (P := Window.direction R (fun _ => i.val s) s)
    (G := G (move (i.val s) s)) _ rfl (hr.zero s) ht
      (fun j hj => hg j (mem_range.mpr hj)) hs f x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
