module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Opening

/-! Select all alarm lists before any exploration. Every alarm
entry lies in a strictly finer box, including entries selected
from geometric paths never visited by the random exploration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset MeasureTheory
open Raw (Weight Probe Panel Screen survey marginal)
open March (Band Zone)
open Frontier (Layout)
open Mesh (capacity)
open Real (exp)
open scoped Classical

variable {T U W : Type} [Fintype T] [DecidableEq U] [Fintype U]
    {R k m n w pivot last N : ℕ} {p α s b A₀ : ℝ}
    {M : Mesh T R k} {A : Archive U}
    {F : Folder M A p (ratio k (R^2) m)}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {P : Panel T W} {V : T → Probe Λ W} {μ ν : Weight Λ W}
    {C : T → Finset (Finset T)} {i : T}
    [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]
    [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]

structure Renewal (F : Folder M A p (ratio k (R^2) m)) where
  use : T → T → Prop
  height : ∀ i, F.height (F.level i) ≤ 2*M.width i
  later : ∀ i j, use i j → F.level i < F.level j
  finer : ∀ i j, use i j → 3*M.side j ≤ M.side i
  small : ∀ i j, use i j → span R k m*M.side j ≤ spacing (M.limit i) (R^2)

namespace Renewal

variable (e : Renewal F) (c : Choice R k m α s b) (pivot last : ℕ)

include c in
theorem band (i : T) : ∃ n, Band (M.middle (e.use i) i) (course F pivot last) m n (R^2)
    (M.limit i) (spacing (M.limit i) (R^2)) (11*M.width i/30) :=
  M.inner_band (pow_pos c.large _) c.depth i (e.use i) (fun _ _ => Iff.rfl) (e.small i)

def alarm (i : T) :=
  (Raw.census (c.budget M) (e.band c pivot last i).choose_spec
    (M.limit_pos i).le (Frontier.Children (course F pivot last) i)).lists

theorem within {S : Finset T} {j : T} (hs : S ∈ e.alarm c pivot last i) (hj : j ∈ S) :
    F.level i < F.level j ∧ dist (M.center i) (M.center j) + 2*M.width j ≤ M.width i := by
  change S ∈ Sweep.choices (Tree.roots grid M.balls m ((e.band c pivot last i).choose+1)
    (M.center i) (M.limit i) (spacing (M.limit i) (R^2)) (R^2))
    (Frontier.Children (course F pivot last) i) at hs
  obtain ⟨_,_,_,h⟩ := Sweep.mem_choices.mp hs
  exact ⟨h.later j hj,M.inside (pow_pos c.large _) hs hj⟩

theorem step (hu : F.level i ≤ last)
    (hw : (V i).ref.law = Frontier.reference (course F pivot last) μ.law ν.law i)
    (hf : (∫ x, (V i).first x ∂(V i).ref.law) ≤ exp (-(b*R)))
    {ex : Frontier.Exterior (Pattern 2 Λ × W)}
    (hb : Frontier.Boundary (survey V (theta R) (e.alarm c pivot last))
      (course F pivot last) μ.law i ex ((V i).ref.posterior (V i).wall))
    (hs : ∀ x, Screen (M.middle (e.use i) i) (course F pivot last)
      (M.limit i) (11*M.width i/30) P V (V i).ref (V i).full (V i).fixed x x
        (theta R) (V i).read.view) :
    Frontier.Step (survey V (theta R) (e.alarm c pivot last)) (course F pivot last)
      μ.law ν.law (exp (-(b*R))) (gain R s) (8/theta R) i :=
  Raw.step (c.budget M) (e.band c pivot last i).choose_spec (M.limit_pos i).le
    (F.register pivot last _ (le_max_left _ _))
    (F.middle pivot last (pow_pos c.large _) (le_max_right _ _) (e.height i)
      (e.use i) (e.later i) (e.finer i))
    (c.inner _ (M.limit_pos i)) rfl hu hw hf hb hs

end Renewal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
