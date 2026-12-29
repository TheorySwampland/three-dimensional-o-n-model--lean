module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize.Similarity

/-! Center a nonempty diagram at one of its nodes and set its diameter
to one. The empty diagram is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize

variable {s : Shape} {A B : ℝ}

theorem diameter_pos (hB : 0 < B) (x : Data s) (i : Node s) : 0 < diameter B x :=
  (positive hB x i).trans_le (Volume.size_le (center x) (size B x) i)

def atNode (hB : 0 < B) (x : Drawing A B s) (i : Node s) : Drawing A B s :=
  transform (inv_pos.mpr (diameter_pos hB x.val i)) (center x.val i) x

@[simp] theorem center_atNode (hB : 0 < B) (x : Drawing A B s) (i : Node s) :
    center (atNode hB x i).val i = 0 := by
  unfold atNode transform
  rw [center_data, point, sub_self, smul_zero]

@[simp] theorem diameter_atNode (hB : 0 < B) (x : Drawing A B s) (i : Node s) :
    diameter B (atNode hB x i).val = 1 := by
  unfold atNode transform
  rw [diameter_data, inv_mul_cancel₀ (diameter_pos hB x.val i).ne']

@[simp] theorem budget_atNode (hB : 0 < B) (x : Drawing A B s) (i : Node s) :
    budget B (atNode hB x i).val = budget B x.val :=
  budget_data (inv_pos.mpr (diameter_pos hB x.val i)) (center x.val i) x.val

def drawing (hB : 0 < B) (x : Drawing A B s) : Drawing A B s := by
  classical
  exact if h : Nonempty (Node s) then atNode hB x (Classical.choice h) else x

theorem drawing_of_nonempty (hB : 0 < B) (x : Drawing A B s) (h : Nonempty (Node s)) :
    drawing hB x = atNode hB x (Classical.choice h) := by
  unfold drawing
  rw [dite_eq_left h]

@[simp] theorem drawing_of_empty [IsEmpty (Node s)] (hB : 0 < B) (x : Drawing A B s) :
    drawing hB x = x := by
  unfold drawing
  rw [dite_eq_right (not_nonempty_iff.mpr ‹_›)]

theorem drawing_unit (hB : 0 < B) (x : Drawing A B s) (h : Nonempty (Node s)) :
    diameter B (drawing hB x).val = 1 ∧ ∃ i, center (drawing hB x).val i = 0 := by
  rw [drawing_of_nonempty hB x h]
  exact ⟨diameter_atNode hB x _, Classical.choice h, center_atNode hB x _⟩

@[simp] theorem budget_drawing (hB : 0 < B) (x : Drawing A B s) :
    budget B (drawing hB x).val = budget B x.val := by
  rcases isEmpty_or_nonempty (Node s) with h | h
  · let _ : IsEmpty (Node s) := h
    rw [drawing_of_empty]
  · rw [drawing_of_nonempty hB x h, budget_atNode]

def graph (hB : 0 < B) (ω : Graph A B) : Graph A B := ⟨ω.1, drawing hB ω.2⟩

def repr (hB : 0 < B) (ω : Graph A B) : Data ω.1 := (drawing hB ω.2).val

theorem repr_geometry (hB : 0 < B) (ω : Graph A B) :
    IsEmpty (Node ω.1) ∨ (diameter B (repr hB ω) = 1 ∧ ∃ i, center (repr hB ω) i = 0) :=
  (isEmpty_or_nonempty (Node ω.1)).imp_right (drawing_unit hB ω.2)

@[simp] theorem repr_budget (hB : 0 < B) (ω : Graph A B) :
    budget B (repr hB ω) = cost ω :=
  budget_drawing hB ω.2

@[simp] theorem cost_graph (hB : 0 < B) (ω : Graph A B) :
    cost (graph hB ω) = cost ω :=
  repr_budget hB ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize
end
