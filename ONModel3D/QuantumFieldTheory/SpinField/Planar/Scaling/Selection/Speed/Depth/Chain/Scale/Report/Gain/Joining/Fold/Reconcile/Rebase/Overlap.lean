module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Direction

/-! At every late visit the entire recorded interval has the true invertible steps of its local rows. A single degree cutoff works for both signs of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Filter Finset Module Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open Selection.Path Selection.Path.Series
open Meet.Weight (actual)
open scoped Topology Classical

variable {A X ι : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι] [DecidableEq ι]
    {g : Filter ℕ} [g.NeBot] {m : ℕ} {K : Channel m A} {q : Letters A}
    {Z : ℕ → ℤ → Letters A} {b : Module.Basis ι ℝ X} {D : Detector A X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {Z₀ : ∀ s i, Reading.Sample (Test.tests A) (Z s i)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {w J : ℕ → ℝ}
    (ha : Ray.Aligned g Z b D p G) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hx : Label.Exact g (actual w J)
      (Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K)) R)
    (hr : Compare.Response g (actual w J)
      (Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K))
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)

include ha hw hJ hx hr

set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem lines (e : Letter.Experiment K b D p q) (k : ℕ) :
    ∀ᶠ s in g, Signed (fun r => (measured_rows G r).forward (D.pull K)) R
      (actual w J) s k := by
  have h₁ := Ancestor.Coordinate.Forward.transition hx hr
  have h₂ := hJ.contains hw (Lag.Align.reversible ha e) 1
  filter_upwards [h₁,h₂,Lag.Align.central ha hw hJ hx hr k] with s ht hu hc
  rw [one_mul] at hu
  refine ⟨hc,?_,?_⟩
  · intro i hi hi'
    have he := ht i hi hi'
    rw [Row.rows,Row.index,ite_eq_left hi] at he
    exact he
  intro i hi
  have he := Depth.inside ((Row.index_dist w J s i).trans_lt (Nat.cast_lt.mp hu))
  rw [Row.index,ite_eq_left hi] at he
  exact he

theorem signed_overlap (e : Letter.Experiment K b D p q) (k : ℕ) :
    ∀ᶠ s in g, ∀ i : ℤ, (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      i.natAbs ≤ actual w J s → ∀ j j' : ℕ, j ≤ actual w J s → j' ≤ actual w J (move i s) →
      (j':ℤ) = j+i →
      Lag.Align.Through k ((chart R (move i s) j').comp (Lag.Ordinary.argument R s i))
        (chart R s j) := by
  have hv := lines ha hw hJ hx hr e k
  filter_upwards [hv,Lag.Ordinary.previous hw hJ hv] with s hs ht i hi hi' j j' hj hj' he
  exact hs.align (ht i hi) hr.zero hi' hj hj' he

theorem overlap (e : Letter.Experiment K b D p q) (k : ℕ) :
    ∀ᶠ s in g, ∀ i : ℕ, (i:ℝ) ≤ Meet.Weight.threshold w J s →
      ∀ j : ℕ, i+j ≤ actual w J s → j ≤ actual w J (visit s i) →
      Lag.Align.Through k ((chart R (visit s i) j).comp (Lag.Ordinary.argument R s (-(i:ℤ))))
        (chart R s (i+j)) := by
  filter_upwards [signed_overlap ha hw hJ hx hr e k] with s hs i hi j hj hj'
  exact hs (-(i:ℤ)) (by simpa using hi) (by omega) (i+j) j hj hj' (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end
