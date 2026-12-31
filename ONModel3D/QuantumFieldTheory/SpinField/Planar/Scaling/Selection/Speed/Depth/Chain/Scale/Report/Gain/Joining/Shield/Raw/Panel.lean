module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Run

/-! A posterior record has a fixed initial part and at most one
entry per task. A larger disclosure contains the entire information
needed to decide that task’s hit. This remains true after any update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

open Function
open Sweep (State Status start exposed)
variable {T : Type} [Fintype T] {i j : T} {s : State T} {v : Status}
    {x y x' y' : (Pattern 2 Λ × W)} {D F : Evidence W}

structure Panel (T W : Type) where
  one : T → Evidence W
  all : T → Evidence W

namespace Panel

variable (P : Panel T W)

def item (i : T) : Status → Evidence W
  | .fresh => .empty W
  | .agree | .first => P.one i
  | .second | .hit => P.all i

def merge (D : Evidence W) (f : T → Evidence W) : Evidence W where
  pins := D.pins ∪ univ.biUnion (fun i => (f i).pins)
  code u z := D.code u z ∧ ∀ i, (f i).code u z
  equiv :=
    ⟨fun _ => ⟨D.equiv.refl _,fun _ => (f _).equiv.refl _⟩,
      fun h => ⟨D.equiv.symm h.1,fun i => (f i).equiv.symm (h.2 i)⟩,
      fun h g => ⟨D.equiv.trans h.1 g.1,
        fun i => (f i).equiv.trans (h.2 i) (g.2 i)⟩⟩

def stage (D : Evidence W) (s : State T) := merge D (fun i => P.item i (s i))

theorem stage_start (D : Evidence W) : P.stage D (start T) = D := by
  have h : ∀ i, P.item i (start T i) = .empty W := fun _ => rfl
  cases D
  simp [stage,merge,h,Evidence.empty,Evidence.record]

theorem prior (D : Evidence W) (s : State T) : D.Adds (P.stage D s) :=
  ⟨subset_union_left,fun _ _ h => h.1⟩

theorem records (D : Evidence W) (s : State T) (i : T) :
    (P.item i (s i)).Adds (P.stage D s) :=
  ⟨fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩),fun _ _ h => h.2 i⟩

theorem stage_same :
    (P.stage D s).same x y ↔ D.same x y ∧ ∀ i, (P.item i (s i)).same x y := by
  refine ⟨fun h => ⟨(P.prior D s).same h,fun i => (P.records D s i).same h⟩,?_⟩
  rintro ⟨hd,hp⟩
  refine ⟨?_,hd.2,fun i => (hp i).2⟩
  intro u hu
  rcases mem_union.mp hu with h|h
  · exact hd.1 _ h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (hp i).1 _ hi

theorem adds (D : Evidence W) (hi : s i = .fresh) (v : Status) :
    (P.stage D s).Adds (P.stage D (update s i v)) := by
  constructor
  · intro k hk
    rcases mem_union.mp hk with h|h
    · exact mem_union_left _ h
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
    dsimp only at he
    by_cases hn : j = i
    · subst j
      rw [hi] at he
      exact (notMem_empty _ he).elim
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,by simpa only [update_of_ne hn] using he⟩)
  intro u z h
  refine ⟨h.1,fun j => ?_⟩
  dsimp only
  by_cases hn : j = i
  · subst j
    rw [hi]
    rfl
  simpa only [update_of_ne hn] using h.2 j

theorem updated (hi : s i = .fresh) :
    (P.stage D (update s i v)).same x y ↔
      (P.stage D s).same x y ∧ (P.item i v).same x y := by
  constructor
  · intro h
    refine ⟨(P.adds D hi v).same h,?_⟩
    simpa only [update_self] using (P.records D (update s i v) i).same h
  rintro ⟨h,hv⟩
  obtain ⟨hd,ho⟩ := (P.stage_same).mp h
  refine P.stage_same.mpr ⟨hd,fun j => ?_⟩
  by_cases hn : j = i
  · simpa only [hn,update_self] using hv
  simpa only [update_of_ne hn] using ho j

theorem same_entry (D : Evidence W) (s : State T) (i : T) {u v : Status}
    (he : P.item i u = P.item i v) :
    P.stage D (update s i u) = P.stage D (update s i v) := by
  have h : (fun j => P.item j (update s i u j)) = fun j => P.item j (update s i v j) := by
    funext j
    by_cases hj : j = i
    · simpa only [hj,update_self] using he
    simp only [update_of_ne hj]
  exact congrArg (merge D) h

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
