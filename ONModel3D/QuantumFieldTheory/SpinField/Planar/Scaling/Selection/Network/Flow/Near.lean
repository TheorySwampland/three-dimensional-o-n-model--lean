module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Find a marked sphere of a diagram whose protected shell meets the ball of
a new point, and the magnetic points whose protected balls meet it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

/-- The number of further spheres of an item, or none for a point. -/
def Item.height : Item → ℕ := Sum.elim (fun _ => 0) fun x => x.2.2

theorem Item.measurable_height : Measurable Item.height :=
  measurable_const.sumElim (measurable_snd.comp measurable_snd)

/-- The sphere with number `k` of an item. -/
def Item.sphere (B : Spacing) (k : ℕ) (x : Item) : Sphere :=
  (x.center,⟨x.first * B.val^k,mul_pos x.first_pos (pow_pos B.property k)⟩)

theorem Item.measurable_sphere (B : Spacing) (k : ℕ) : Measurable (Item.sphere B k) :=
  Item.measurable_center.prodMk (Item.measurable_first.mul_const _).subtype_mk

/-- The place of an item and of a sphere in a diagram, numbered by one integer. -/
def slot (w : Family) (m : ℕ) : Item :=
  if h : (Nat.unpair m).1 < w.1 then w.2 ⟨(Nat.unpair m).1,h⟩ else blank

theorem measurable_slot (m : ℕ) : Measurable fun w : Family => slot w m := by
  refine measurable_family fun n => ?_
  by_cases h : (Nat.unpair m).1 < n
  · have he : (fun x : Fin n → Item => slot ⟨n,x⟩ m) = fun x => x ⟨(Nat.unpair m).1,h⟩ :=
      funext fun x => dite_eq_left h
    rw [he]
    exact measurable_pi_apply _
  · have he : (fun x : Fin n → Item => slot ⟨n,x⟩ m) = fun _ => blank :=
      funext fun x => dite_eq_right h
    rw [he]
    exact measurable_const

/-- The sphere with a given number. -/
def markSphere (B : Spacing) (w : Family) (m : ℕ) : Sphere := (slot w m).sphere B (Nat.unpair m).2

/-- The number belongs to a marked sphere of the diagram. -/
def IsMark (w : Family) (m : ℕ) : Prop :=
  0 < (slot w m).marks ∧ (Nat.unpair m).2 ≤ (slot w m).height

/-- The protected shell of a sphere meets the ball of a new point. -/
def Meets (A : ℝ) (s q : Sphere) : Prop :=
  s.2.val/A ≤ radius (q.1-s.1) + q.2.val ∧ radius (q.1-s.1) - q.2.val ≤ A*s.2.val

/-- The sphere with this number has to be opened. -/
def Blocks (A : ℝ) (B : Spacing) (m : ℕ) : Set (Family × Sphere) :=
  {p | IsMark p.1 m ∧ Room.MeetsBand A B.val (Nat.unpair m).2 (markSphere B p.1 m) p.2}

theorem measurable_markSphere (B : Spacing) (m : ℕ) : Measurable fun w : Family => markSphere B w m :=
  (Item.measurable_sphere B _).comp (measurable_slot m)

theorem measurable_gap : Measurable fun p : Sphere × Sphere => radius (p.2.1-p.1.1) :=
  measurable_radius.comp ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))

theorem measurableSet_meets (A : ℝ) : MeasurableSet {p : Sphere × Sphere | Meets A p.1 p.2} := by
  have h₁ : Measurable fun p : Sphere × Sphere => p.1.2.val :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  have h₂ : Measurable fun p : Sphere × Sphere => p.2.2.val :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  exact (measurableSet_le (h₁.div_const A) (measurable_gap.add h₂)).inter
    (measurableSet_le (measurable_gap.sub h₂) (h₁.const_mul A))

theorem measurableSet_blocks (A : ℝ) (B : Spacing) (m : ℕ) : MeasurableSet (Blocks A B m) := by
  have h₁ : MeasurableSet {w : Family | IsMark w m} :=
    ((Item.measurable_marks.comp (measurable_slot m)) measurableSet_Ioi).inter
      (measurableSet_le measurable_const (Item.measurable_height.comp (measurable_slot m)))
  exact (measurable_fst h₁).inter ((((measurable_markSphere B m).comp measurable_fst).prodMk
    measurable_snd) (Room.measurableSet_meetsBand A B.val (Nat.unpair m).2))

/-- The first sphere which has to be opened. -/
def firstMark (A : ℝ) (B : Spacing) (p : Family × Sphere) : ℕ := sInf {m | p ∈ Blocks A B m}

theorem measurable_firstMark (A : ℝ) (B : Spacing) : Measurable (firstMark A B) := by
  have hE := measurableSet_blocks A B
  refine measurable_to_countable' fun k => ?_
  have he : firstMark A B ⁻¹' {k} = (Blocks A B k ∩ ⋂ m, ⋂ (_ : m < k), (Blocks A B m)ᶜ) ∪
      {p | k = 0 ∧ ∀ m, p ∉ Blocks A B m} := by
    ext p
    constructor
    · intro h
      have h' : sInf {m | p ∈ Blocks A B m} = k := h
      rcases Set.eq_empty_or_nonempty {m | p ∈ Blocks A B m} with h₀ | h₀
      · refine Or.inr ⟨?_,fun m hm => ?_⟩
        · rw [← h',h₀,Nat.sInf_empty]
        · exact (h₀ ▸ (show m ∈ {m | p ∈ Blocks A B m} from hm) : m ∈ (∅ : Set ℕ))
      · refine Or.inl ⟨h' ▸ Nat.sInf_mem h₀,mem_iInter.mpr fun m => mem_iInter.mpr fun hm => ?_⟩
        exact Nat.notMem_of_lt_sInf (h'.symm ▸ hm)
    · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · refine le_antisymm (Nat.sInf_le h₁) (le_of_not_gt fun hlt => ?_)
        have hm : firstMark A B p ∈ {m | p ∈ Blocks A B m} := Nat.sInf_mem ⟨k,h₁⟩
        exact (mem_iInter.mp (mem_iInter.mp h₂ _) hlt) hm
      · have h₀ : {m | p ∈ Blocks A B m} = ∅ := eq_empty_of_forall_notMem h₂
        change sInf {m | p ∈ Blocks A B m} = k
        rw [h₀,Nat.sInf_empty,h₁]
  rw [he]
  refine ((hE k).inter (.iInter fun m => .iInter fun _ => (hE m).compl)).union ?_
  by_cases hk : k = 0
  · have : {p | k = 0 ∧ ∀ m, p ∉ Blocks A B m} = ⋂ m, (Blocks A B m)ᶜ := by
      ext p
      simp [hk]
    rw [this]
    exact .iInter fun m => (hE m).compl
  · have : {p : Family × Sphere | k = 0 ∧ ∀ m, p ∉ Blocks A B m} = ∅ := by
      ext p
      simp [hk]
    rw [this]
    exact .empty

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
