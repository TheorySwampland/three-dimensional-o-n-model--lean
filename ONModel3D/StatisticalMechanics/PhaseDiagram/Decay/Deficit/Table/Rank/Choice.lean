module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Vertex
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Plane

/-! The tables of partner rows of positive/rankgraph.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type}

/-- The vertices of `B` choose a partner and a row for each of the nine directions, the vertices
of `H` for each of the three coordinates. A row vanishes outside the vertex and its partner. The
rows of `B` are differences when the partner is in `B`, and all directions which join one pair
span at most two dimensions. -/
structure Choice (B H : Finset V) where
  partner : V → Fin 9 → V
  row : V → Fin 9 → V → Fin 3 → ℝ
  axis : V → Fin 3 → V
  line : V → Fin 3 → V → Fin 3 → ℝ
  disjoint : Disjoint B H
  partner_ne : ∀ i ∈ B, ∀ a, partner i a ≠ i
  row_self : ∀ i ∈ B, ∀ a, row i a i = direction a
  row_partner : ∀ i ∈ B, ∀ a, partner i a ∈ B → row i a (partner i a) = -direction a
  row_zero : ∀ i ∈ B, ∀ a k, k ≠ i → k ≠ partner i a → row i a k = 0
  plane : ∀ i ∈ B, ∀ j, finrank ℝ (Submodule.span ℝ
    (direction '' {a | partner i a = j ∨ j ∈ B ∧ partner j a = i})) ≤ 2
  axis_ne : ∀ i ∈ H, ∀ c, axis i c ≠ i
  line_self : ∀ i ∈ H, ∀ c, line i c i = Pi.single c 1
  line_zero : ∀ i ∈ H, ∀ c k, k ≠ i → k ≠ axis i c → line i c k = 0

namespace Choice

variable {B H : Finset V} (X : Choice B H)

/-- All rows. -/
def rows : Set (V → Fin 3 → ℝ) :=
  {w | (∃ i ∈ B, ∃ a, X.row i a = w) ∨ ∃ i ∈ H, ∃ c, X.line i c = w}

/-- The rows of `i` with the partner `j`. -/
def edge (i j : V) : Set (V → Fin 3 → ℝ) :=
  {w | (i ∈ B ∧ ∃ a, X.partner i a = j ∧ X.row i a = w) ∨
    i ∈ H ∧ ∃ c, X.axis i c = j ∧ X.line i c = w}

theorem edge_zero (i j : V) (w : V → Fin 3 → ℝ) (hw : w ∈ X.edge i j) (k : V) (hi : k ≠ i)
    (hj : k ≠ j) : w k = 0 := by
  rcases hw with ⟨h, a, rfl, rfl⟩ | ⟨h, c, rfl, rfl⟩
  · exact X.row_zero i h a k hi hj
  · exact X.line_zero i h c k hi hj

theorem inside_univ [Fintype V] : inside X.edge univ = Submodule.span ℝ X.rows := by
  rw [inside]
  congr 1
  ext w
  constructor
  · rintro ⟨i, _, j, _, ⟨h, a, _, e⟩ | ⟨h, c, _, e⟩⟩
    exacts [Or.inl ⟨i, h, a, e⟩, Or.inr ⟨i, h, c, e⟩]
  · rintro (⟨i, h, a, e⟩ | ⟨i, h, c, e⟩)
    exacts [⟨i, mem_univ _, _, mem_univ _, Or.inl ⟨h, a, rfl, e⟩⟩,
      ⟨i, mem_univ _, _, mem_univ _, Or.inr ⟨h, c, rfl, e⟩⟩]

theorem own_front (i : V) (hi : i ∈ B) (A : Finset V) :
    own X.edge i A = front (X.partner i) A := by
  have e : {x : Fin 3 → ℝ | ∃ j ∈ A, ∃ w ∈ X.edge i j, w i = x} =
      direction '' {a | X.partner i a ∈ A} := by
    ext x
    constructor
    · rintro ⟨j, hj, w, ⟨h, a, rfl, rfl⟩ | ⟨h, _⟩, rfl⟩
      · exact ⟨a, hj, (X.row_self i h a).symm⟩
      · exact absurd h (disjoint_left.mp X.disjoint hi)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, _, Or.inl ⟨hi, a, rfl, rfl⟩, X.row_self i hi a⟩
  rw [own, front, e]

theorem plane_single (i : V) (hi : i ∈ B) (v : V) :
    finrank ℝ (Submodule.span ℝ (direction '' {a | X.partner i a = v})) ≤ 2 :=
  (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono fun _ h => Or.inl h))).trans
    (X.plane i hi v)

variable [DecidableEq V]

/-- The lower bound for the mean rank at each vertex. -/
def bound (i : V) (P : Finset V) : ℝ :=
  if i ∈ B then average (fun A => own X.edge i A) (P ∩ univ.image (X.partner i))
    else if i ∈ H then (#{c | X.axis i c ∈ P} : ℝ) / 2 else 0

theorem lower (i : V) : Lower X.edge i (X.bound i) := by
  by_cases hB : i ∈ B
  · have e : X.bound i = fun P => average (fun A => own X.edge i A)
        (P ∩ univ.image (X.partner i)) := funext fun P => by rw [bound, ite_eq_left hB]
    rw [e]
    refine lower_average fun j hj => Set.eq_empty_of_forall_notMem ?_
    rintro w (⟨_, a, rfl, _⟩ | ⟨h, _⟩)
    · exact hj (mem_image_of_mem _ (mem_univ a))
    · exact disjoint_left.mp X.disjoint hB h
  by_cases hH : i ∈ H
  · have e : X.bound i = fun P => (#{c | X.axis i c ∈ P} : ℝ) / 2 :=
      funext fun P => by rw [bound, ite_eq_right hB, ite_eq_left hH]
    rw [e]
    exact lower_axis (X.axis i) fun c =>
      ⟨X.line i c, Or.inr ⟨hH, c, rfl, rfl⟩, X.line_self i hH c⟩
  · intro P _
    simp only [bound, hB, hH, ite_false, sum_const_zero, mul_zero, add_zero]
    positivity

variable [Fintype V]

theorem sum_bound : ∑ i, X.bound i (univ.erase i) ≤ finrank ℝ (Submodule.span ℝ X.rows) := by
  rw [← X.inside_univ]
  exact order_bound X.edge X.edge_zero X.bound X.lower univ

theorem bound_axis (i : V) (hi : i ∈ H) : X.bound i (univ.erase i) = 3/2 := by
  have hB : i ∉ B := fun h => disjoint_left.mp X.disjoint h hi
  rw [bound, ite_eq_right hB, ite_eq_left hi]
  have : ({c | X.axis i c ∈ univ.erase i} : Finset (Fin 3)) = univ := by
    ext c
    simp [X.axis_ne i hi c]
  rw [this, card_univ, Fintype.card_fin]
  norm_num

theorem bound_partner (i : V) (hi : i ∈ B) : X.bound i (univ.erase i) =
    average (fun A => front (X.partner i) A) (univ.image (X.partner i)) := by
  have h : univ.erase i ∩ univ.image (X.partner i) = univ.image (X.partner i) := by
    rw [inter_eq_right]
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    exact mem_erase.mpr ⟨X.partner_ne i hi a, mem_univ _⟩
  rw [bound, ite_eq_left hi, h]
  congr 1
  funext A
  rw [X.own_front i hi]

end Choice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
