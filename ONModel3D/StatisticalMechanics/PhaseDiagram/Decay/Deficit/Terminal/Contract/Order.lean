module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Bend

/-! For every contracted slot the earlier endpoint is its producer and the later
one consumes it. At any cut, the active slots go from a processed to an unprocessed endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Symmetric

variable {J I : Type} [DecidableEq J] [Fintype J] [DecidableEq I]

/-- Each slot joins two ordered factors. Ties between nonadjacent factors do not
affect the allowed orders. -/
structure Order (J I : Type) where
  before : J → I
  after : J → I
  time : I → ℕ
  lt : ∀ a, time (before a) < time (after a)

namespace Order

variable (τ : Order J I) (s : Finset I) (i : I)

def inputs : Finset J := univ.filter fun a => τ.after a = i
def outputs : Finset J := univ.filter fun a => τ.before a = i
def incident : Finset J := univ.filter fun a => τ.before a = i ∨ τ.after a = i
def closed : Finset J := univ.filter fun a => τ.after a ∈ s
def live : Finset J := univ.filter fun a => τ.before a ∈ s ∧ τ.after a ∉ s

omit [DecidableEq J] in
@[simp] theorem mem_inputs {a : J} : a ∈ τ.inputs i ↔ τ.after a = i := by simp [inputs]
omit [DecidableEq J] in
@[simp] theorem mem_outputs {a : J} : a ∈ τ.outputs i ↔ τ.before a = i := by simp [outputs]
omit [DecidableEq J] in
@[simp] theorem mem_incident {a : J} :
    a ∈ τ.incident i ↔ τ.before a = i ∨ τ.after a = i := by simp [incident]
omit [DecidableEq J] in
@[simp] theorem mem_closed {a : J} : a ∈ τ.closed s ↔ τ.after a ∈ s := by simp [closed]
omit [DecidableEq J] in
@[simp] theorem mem_live {a : J} :
    a ∈ τ.live s ↔ τ.before a ∈ s ∧ τ.after a ∉ s := by simp [live]

theorem out : τ.incident i \ τ.inputs i = τ.outputs i := by
  ext a
  simp only [mem_sdiff,mem_incident,mem_inputs,mem_outputs]
  refine ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,?_⟩⟩
  exact fun hi => (ne_of_lt (τ.lt a)) (congrArg _ (h.trans hi.symm))

/-- All factors strictly earlier than a processed one have been processed. -/
def Lower : Prop := ∀ i ∈ s, ∀ j, τ.time j < τ.time i → j ∈ s

omit [DecidableEq J] [Fintype J] in
theorem lower_erase (h : τ.Lower s) (hm : ∀ j ∈ s, τ.time j ≤ τ.time i) :
    τ.Lower (s.erase i) := by
  intro j hj v hv
  have hj' := (mem_erase.mp hj).2
  exact mem_erase.mpr ⟨fun he => (ne_of_lt (hv.trans_le (hm j hj'))) (congrArg _ he),
    h _ hj' _ hv⟩

omit [DecidableEq J] in
theorem current_input (h : τ.Lower s) (hi : i ∈ s) : τ.inputs i ⊆ τ.live (s.erase i) := by
  intro a ha
  have he := (τ.mem_inputs i).mp ha
  have hv := τ.lt a
  rw [he] at hv
  simp only [mem_live,he]
  exact ⟨mem_erase.mpr ⟨fun e => hv.ne (congrArg _ e),h i hi _ hv⟩,notMem_erase _ _⟩

theorem current_output : Disjoint (τ.live (s.erase i)) (τ.incident i \ τ.inputs i) := by
  rw [out]
  refine disjoint_left.mpr fun a ha ho => ?_
  exact (mem_erase.mp ((τ.mem_live _).mp ha).1).1 ((τ.mem_outputs i).mp ho)

omit [DecidableEq J] in
theorem no_past (hm : ∀ j ∈ s, τ.time j ≤ τ.time i) :
    Disjoint (τ.incident i) (τ.closed (s.erase i)) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨hna,hm'⟩ := mem_erase.mp ((τ.mem_closed _).mp hb)
  have he := ((τ.mem_incident _).mp ha).resolve_right hna
  exact (τ.lt a).not_ge (he ▸ hm _ hm')

theorem closed_step (hi : i ∈ s) :
    τ.closed s = τ.inputs i ∪ τ.closed (s.erase i) := by
  ext a
  simp only [mem_closed,mem_union,mem_inputs,mem_erase]
  by_cases ha : τ.after a = i <;> simp [ha,hi]

theorem live_step (hi : i ∈ s) (hm : ∀ j ∈ s, τ.time j ≤ τ.time i) :
    τ.live s = (τ.live (s.erase i) \ τ.inputs i) ∪ (τ.incident i \ τ.inputs i) := by
  rw [out]
  ext a
  simp only [mem_live,mem_union,mem_sdiff,mem_inputs,mem_outputs,mem_erase]
  by_cases ha : τ.before a = i
  · have ht := τ.lt a
    rw [ha] at ht
    have hn : τ.after a ∉ s := fun h => ht.not_ge (hm _ h)
    simp [ha,hi,hn]
  · by_cases hb : τ.after a = i <;> simp [ha,hb,hi]

end Order

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
