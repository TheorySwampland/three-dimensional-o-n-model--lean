module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Integrated

/-! Two variables per occurrence. The site blocks partition exactly the
set of copied variables, even for a graph with repeated edges and loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

structure Incidence (V α ι : Type) where
  occurrence : Finset α
  vertex : α → V
  X : α ↪ ι
  Y : α ↪ ι
  copy : ι ↪ ι
  separate : Disjoint (occurrence.map X) (occurrence.map Y)

namespace Incidence

variable {V α ι : Type} (D : Incidence V α ι)

def circleX : α ↪ ι := D.X.trans D.copy

def circleY : α ↪ ι := D.Y.trans D.copy

variable [DecidableEq ι]

def wires : Finset ι := D.occurrence.map D.X ∪ D.occurrence.map D.Y

theorem card_wires : D.wires.card = D.occurrence.card + D.occurrence.card := by
  rw [wires,Finset.card_union_of_disjoint D.separate,Finset.card_map,Finset.card_map]

variable [DecidableEq V]

def localSlots (v : V) := D.occurrence.filter (fun i => D.vertex i = v)

def localVars (v : V) : Finset ι :=
  (D.localSlots v).map D.circleX ∪ (D.localSlots v).map D.circleY

def single (w : V → Profile) (v : V) : Poly ι :=
  let E := D.localSlots v
  polar (E.map D.circleX) (E.map D.circleY) E.card 0 (radial E.card (w v).val)

omit [DecidableEq ι] in
theorem local_subset (v : V) : D.localSlots v ⊆ D.occurrence := Finset.filter_subset _ _

omit [DecidableEq ι] in
theorem local_disjoint {v u : V} (h : v ≠ u) : Disjoint (D.localSlots v) (D.localSlots u) := by
  apply Finset.disjoint_left.mpr
  intro i hv hu
  exact h ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hu).2)

omit [DecidableEq ι] in
theorem separate_copies (v u : V) :
    Disjoint ((D.localSlots v).map D.circleX) ((D.localSlots u).map D.circleY) := by
  rw [circleX,circleY,← Finset.map_map,← Finset.map_map,Finset.disjoint_map]
  exact D.separate.mono (Finset.map_subset_map.mpr (D.local_subset v))
    (Finset.map_subset_map.mpr (D.local_subset u))

theorem disjoint_vars (v u : V) (h : v ≠ u) : Disjoint (D.localVars v) (D.localVars u) := by
  rw [localVars,localVars,Finset.disjoint_union_left,Finset.disjoint_union_right,
    Finset.disjoint_union_right]
  exact ⟨⟨(Finset.disjoint_map _).mpr (D.local_disjoint h),D.separate_copies v u⟩,
    ⟨(D.separate_copies u v).symm,(Finset.disjoint_map _).mpr (D.local_disjoint h)⟩⟩

theorem single_supported (w : V → Profile) (v : V) :
    Supported (D.localVars v) (D.single w v) := polar_supported _ _ _ _ _

theorem single_regular [Fintype ι] (w : V → Profile) (v : V) :
    Regular (D.localSlots v).card (D.single w v) :=
  (w v).property.regular_site (D.separate_copies v v) (Finset.card_map _) (Finset.card_map _)

variable [Fintype V]

omit [DecidableEq ι] in
theorem sum_local_card : (∑ v, (D.localSlots v).card) = D.occurrence.card :=
  (Finset.card_eq_sum_card_fiberwise (f := D.vertex)
    (t := Finset.univ) (s := D.occurrence) (fun _ _ => Finset.mem_univ _)).symm

theorem union_localVars : Finset.univ.biUnion D.localVars = D.wires.map D.copy := by
  rw [wires,Finset.map_union,Finset.map_map,Finset.map_map]
  ext i
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,localVars,Finset.mem_union,
    Finset.mem_map,localSlots,Finset.mem_filter,circleX,circleY]
  constructor
  · rintro ⟨v,(⟨a,⟨ha,_⟩,he⟩|⟨a,⟨ha,_⟩,he⟩)⟩
    · exact .inl ⟨a,ha,he⟩
    · exact .inr ⟨a,ha,he⟩
  · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
    · exact ⟨D.vertex a,.inl ⟨a,⟨ha,rfl⟩,he⟩⟩
    · exact ⟨D.vertex a,.inr ⟨a,⟨ha,rfl⟩,he⟩⟩

def siteFactor (w : V → Profile) : Poly ι := blocks D.localVars (D.single w) Finset.univ

theorem site_supported (w : V → Profile) :
    Supported (D.wires.map D.copy) (D.siteFactor w) := by
  rw [← D.union_localVars]
  exact supported_blocks _ _ _

theorem site_regular [Fintype ι] (w : V → Profile) :
    Regular D.occurrence.card (D.siteFactor w) := by
  have h := regular_blocks D.disjoint_vars (D.single_supported w) (D.single_regular w) Finset.univ
  rw [D.sum_local_card] at h
  exact h

end Incidence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
