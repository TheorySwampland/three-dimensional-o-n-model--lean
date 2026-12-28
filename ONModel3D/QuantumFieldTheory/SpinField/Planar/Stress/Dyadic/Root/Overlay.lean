module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Compare

/-! Superposition of two locally finite marked nets. In each direction
the input is a subtable of the very same clipped table around the old
root. The two full endpoints thus coincide for each realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

structure Overlay (Ω I : Type*) where
  anchor : Ω → I → Site
  labels : Ω → Site → Finset I
  mem : ∀ ω x i, i ∈ labels ω x ↔ anchor ω i = x
  color : I → Bool
  rank : Ω → I → ℝ
  table : Ω → I → Finset I
  read : Ω → I → Finset I → Observable

namespace Overlay

variable {Ω I : Type*} [DecidableEq I] (P : Overlay Ω I)

def select (b : Bool) (S : Finset I) : Finset I := S.filter fun i => P.color i = b

/-- Marks belong to the net being inserted. Roots include both colors,
since an insertion may create a new root. -/
def update (b : Bool) : Update Ω I I where
  roots := P.labels
  marks ω x := P.select b (P.labels ω x)
  active ω i := P.select b (P.table ω i)
  rank := P.rank
  read ω i S := P.read ω i (P.select (!b) (P.table ω i) ∪ S)

def Local (r : ℕ) (ω : Ω) : Prop :=
  ∀ i, ∀ j ∈ P.table ω i, P.anchor ω j - P.anchor ω i ∈ box r

def Distinct (ω : Ω) : Prop :=
  ∀ i j, P.color i = P.color j → P.rank ω i = P.rank ω j → i = j

def Inactive (ω : Ω) : Prop :=
  ∀ i S, i ∉ S → P.read ω i S = 0

def single (b : Bool) (ω : Ω) : Observable :=
  ∑ i ∈ P.select b (P.labels ω 0), P.read ω i (P.select b (P.table ω i))

def joint (ω : Ω) : Observable :=
  ∑ i ∈ P.labels ω 0, P.read ω i (P.table ω i)

theorem final_eq (b : Bool) : (P.update b).final = P.joint := by
  have he (S : Finset I) : P.select (!b) S ∪ P.select b S = S := by
    ext i
    cases bi : P.color i <;> cases b <;> simp [select,bi]
  funext ω
  simp only [Update.final,update,joint,he]

variable {P} {ω : Ω} {r : ℕ}

theorem Inactive.initial_eq (h : P.Inactive ω) (b : Bool) :
    (P.update b).initial ω = P.single (!b) ω := by
  simp only [Update.initial,update,Finset.union_empty,single]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi hn
  exact h _ _ (fun hm => hn (Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hm).2⟩))

theorem Local.ordered (h : P.Local r ω) (hd : P.Distinct ω) (b : Bool) :
    (P.update b).Ordered r ω := by
  constructor
  · intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact huv (((P.mem _ _ _).mp (Finset.mem_filter.mp hi).1).symm.trans
      ((P.mem _ _ _).mp (Finset.mem_filter.mp hj).1))
  · intro i hi j hj
    change j ∈ P.select b (P.table ω i) at hj
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hj
    have hu := h i j hm
    rw [(P.mem ω 0 i).mp hi,sub_zero] at hu
    exact Finset.mem_biUnion.mpr ⟨_,hu,Finset.mem_filter.mpr ⟨(P.mem _ _ _).mpr rfl,hb⟩⟩
  · intro i _ j hj k hk he
    change j ∈ P.select b (P.table ω i) at hj
    change k ∈ P.select b (P.table ω i) at hk
    exact hd j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm) he

end Overlay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
