module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Range

/-! Assemble exact local moments at the two ends of each signed displacement. The available window may be shortened before the rows are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

open Filter Reference Meet Actual
open Meet.Weight (actual threshold)
open Meet.Resolvent (Sequence)
open Lag.Ordinary (argument)
open Lag.Panel (Same localWords)
open Rebase (chart)
open Depth (move)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {g : Filter ℕ} {U : ℤ → Expansion ℕ A X} {w J J' : ℕ → ℝ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {a : ℕ → Test.Dual A} {u : ℕ → Row (Test.tests A) X} {k : ℕ}

def Line (w J : ℕ → ℝ) (U : ℤ → Expansion ℕ A X)
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))) (s k : ℕ) : Prop :=
  (∀ j ≤ actual w J s, ∀ hb : TreeJet.Baseline U s (-(j:ℤ)), ∀ S : Finset Site, ∀ x : X,
    (TreeJet.table hb S x).law 1 = 1) ∧
  ∀ i : ℤ, (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s → i.natAbs ≤ actual w J s →
    ∀ j j' : ℕ, j ≤ actual w J s → j' ≤ actual w J (move i s) → (j':ℤ) = j+i →
      Substitution.Common U s j (move i s) j' k (argument R s i)

theorem line (hw : PositiveScale g w) (hJ : Depth.Common g w J')
    (hn : ∀ᶠ s in g, actual w J' s ≤ actual w J s)
    (hR : ∀ s, R s 0 = 0) (ha : ∀ s, a s (Test.tests A).one = 1)
    (h : ∀ᶠ s in g, ∀ j ≤ actual w J s, 1 ≤ actual w J s →
      Same (chart R s j) U (localWords (a (Rebase.visit s j)) (u (Rebase.visit s j))) s j)
    (hp : ∀ᶠ s in g, ∀ i : ℤ, (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
      i.natAbs ≤ actual w J s → ∀ j j' : ℕ, j ≤ actual w J s → j' ≤ actual w J (move i s) →
      (j':ℤ) = j+i → Lag.Align.Through k ((chart R (move i s) j').comp (argument R s i))
        (chart R s j)) :
    ∀ᶠ s in g, Line w J' U R s k := by
  have h₀ : ∀ᶠ s in g, ∀ j ≤ actual w J' s,
      Same (chart R s j) U (localWords (a (Rebase.visit s j)) (u (Rebase.visit s j))) s j := by
    filter_upwards [h,hn,hw.large,(Coupling.graph_room hw hJ).interior 1] with s hs ht hv hu j hj
    have h₁ := lower_depth w 1 s
    rw [Nat.cast_one,one_mul] at h₁
    exact hs j (hj.trans ht) (((Nat.one_le_cast.mp (hv.trans h₁)).trans hu).trans ht)
  have hz (s j : ℕ) : chart R s j 0 = 0 := Actual.Window.direction_zero hR _ _
  filter_upwards [h₀,hp,hn,hw.large,Lag.Ordinary.previous hw hJ (h₀.and hn)] with
    s hs hp' hN hw' hv
  refine ⟨fun j hj => Ladder.total (hs j hj) (hz _ _) (ha _),?_⟩
  intro i hi hi' j j' hj hj' he lab v S h x n hnk
  obtain ⟨ha',hN'⟩ := hv i hi
  have ht := hi.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hN) (zero_le_one.trans hw')))
  have he' : Rebase.visit (move i s) j' = Rebase.visit s j := by
    unfold Rebase.visit
    rw [Rebase.same_time,show i-(j':ℤ) = -(j:ℤ) by omega]
  have hu := ha' j' hj'
  rw [he'] at hu
  exact Rebase.compare (hs j hj) hu (hz _ _) (hz _ _) (Lag.Ordinary.argument_zero hR s i)
    (hp' i ht (hi'.trans hN) j j' (hj.trans hN) (hj'.trans hN') he)
    lab h x hnk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
