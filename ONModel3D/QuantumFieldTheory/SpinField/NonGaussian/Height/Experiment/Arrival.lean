module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Count

/-! Read the chronological entry step without inspecting the height.
The same step is used for every choice of the new wave. Earlier
entries are tested on the strict prefix, including repeated visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open Budget
open scoped Classical

variable {I : Type} {w p : List I} {x : I} {hit good : I → Prop}

def entry (hit : I → Prop) (w : List I) := w.findIdx fun x => decide (hit x)

def position (loc : I → Site) (w : List I) (n : ℕ) : Site :=
  (w[n]?.map loc).getD 0

theorem entry_eq (hp : ∀ z ∈ p, ¬hit z) (hx : hit x) (v : List I) :
    entry hit (p ++ x::v) = p.length := by
  have h : (p.findIdx fun z => decide (hit z)) = p.length :=
    List.findIdx_eq_length.mpr (fun z hz => decide_eq_false (hp z hz))
  rw [entry,List.findIdx_append,h,ite_eq_right (lt_irrefl _),List.findIdx_cons,
    ite_eq_left (decide_eq_true hx),zero_add]

theorem entry_hit {loc : I → Site} {P : Site → Prop}
    (h : ∃ x ∈ w, P (loc x)) : P (position loc w (entry (fun y => P (loc y)) w)) := by
  obtain ⟨p,j,v,rfl,hj,hp,_⟩ := (first_of_forall (hit := fun y => P (loc y))
    (good := fun _ => True) (w := w) h.choose_spec.1 h.choose_spec.2 (by simp)).split
  rw [entry_eq hp hj,position,List.getElem?_append_right le_rfl,Nat.sub_self]
  exact hj

theorem earlier {loc : I → Site} {P : Site → Prop} (h : First hit (fun x => P (loc x)) w)
    {n : ℕ} (hn : n < entry hit w) : P (position loc w n) := by
  obtain ⟨p,j,v,rfl,hj,hp,hq⟩ := h.split
  rw [entry_eq hp hj] at hn
  rw [position,List.getElem?_append_left hn,List.getElem?_eq_getElem hn]
  exact hq _ (List.getElem_mem hn)

def firstStep (loc : I → Site) (K : ℝ) (s : Segment) (w : List I) (b : Site) :=
  entry (fun i => enlarged K s.u b (loc i)) w

variable {loc : I → Site} {K A l : ℝ} {s : Segment} {b : Site} {F : Wave.Space → ℝ}

theorem screen_before (h : screen loc K A s F l b w) {n : ℕ}
    (hn : n < firstStep loc K s w b)
    (hz : enlarged 8 s.v b (position loc w n)) :
    F (point (position loc w n)) ≤ F (center s.u b) + A * (2:ℝ)^s.u * l :=
  earlier (loc := loc) (P := fun z => enlarged 8 s.v b z →
    F (point z) ≤ F (center s.u b) + A * (2:ℝ)^s.u * l) h hn hz

theorem hit_close (h : ∃ j ∈ w, enlarged K s.u b (loc j)) :
    ‖point (position loc w (firstStep loc K s w b)) - center s.u b‖ ≤
      2 * K * (2:ℝ)^s.u :=
  (Inside.norm_sub (entry_hit (P := enlarged K s.u b) h)).trans_eq (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
