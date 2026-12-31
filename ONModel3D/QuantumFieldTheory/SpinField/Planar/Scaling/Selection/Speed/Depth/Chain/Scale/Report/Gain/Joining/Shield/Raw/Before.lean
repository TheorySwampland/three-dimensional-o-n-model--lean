module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Spacing

/-! A local prefix is determined by the shorter initial record and
the prescribed earlier tasks. The same evidence is thus available
on both sides of the exploration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset Function MeasureTheory
open Sweep (State Status start)
open March (Zone Next Spacing)
open Shield.Tree (Balls)
open Frontier (Layout)
open scoped Classical

variable {T E W : Type} [MetricSpace E] {B : Balls T E} {Z : Zone B} {L : Layout T}
    {P : Panel T W} {s : State T} {D F J : Evidence W}
    {i j : T} {Λ : Finset Site}

def earlier (Z : Zone B) (L : Layout T) (i j : T) :=
  Z.use j ∧ i ≠ j ∧ ¬ L.apart i j ∧ B.radius i ≤ B.radius j

def priorState (Z : Zone B) (L : Layout T) (i : T) : State T :=
  fun j => if earlier Z L i j then .agree else .fresh

variable [Fintype T]

theorem priorState_adds (hb : F.Adds D) (hs : Spacing Z L) (hi : Next Z s i) :
    (P.stage F (priorState Z L i)).Adds (P.stage D s) := by
  have he (j) (hj : earlier Z L i j) := hi.earlier hs hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  constructor
  · intro k hk
    rcases mem_union.mp hk with hk|hk
    · exact (P.prior D s).1 (hb.1 hk)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hk
    change k ∈ (P.item j (priorState Z L i j)).pins at hj
    unfold priorState at hj
    split at hj
    · exact (P.records D s j).1 (by rw [he _ ‹_›]; exact hj)
    exact (notMem_empty _ hj).elim
  intro u v h
  refine ⟨hb.2 _ _ h.1,fun j => ?_⟩
  change (P.item j (priorState Z L i j)).code u v
  unfold priorState
  split
  · have ht : (P.item j (s j)).code u v := h.2 j
    rwa [he _ ‹_›] at ht
  rfl

theorem priorState_common {a x y : Pattern 2 Λ × W} {X : T → (Pattern 2 Λ × W) → ℝ}
    (hb : F.Adds D) (hs : Spacing Z L) (hi : Next Z s i)
    (hp : Pair P X D F a a s x y) :
    (P.stage F (priorState Z L i)).same x y := by
  refine P.stage_same.mpr ⟨(hb.same hp.left).symm.trans hp.right,fun j => ?_⟩
  unfold priorState
  split
  · rename_i hj
    exact hp.common j (hi.earlier hs hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)
  exact ⟨fun _ h => (notMem_empty _ h).elim,rfl⟩

theorem initial_mono (P : Panel T W) (s : State T) (h : F.Adds D) :
    (P.stage F s).Adds (P.stage D s) :=
  ⟨union_subset_union h.1 (Subset.refl _),fun _ _ he => ⟨h.2 _ _ he.1,he.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
