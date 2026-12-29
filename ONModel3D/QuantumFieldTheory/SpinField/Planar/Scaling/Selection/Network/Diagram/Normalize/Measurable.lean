module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize

/-! The normalization chooses a node separately for each discrete shape.
Within one shape all of its geometric operations are Borel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize

open QFTInfra.Foundation

variable {s : Shape} {A B : ℝ}

theorem measurable_data {X : Type*} [MeasurableSpace X] {a : X → ℝ} {b : X → Point 2}
    {x : X → Data s} (ha : ∀ t, 0 < a t) (hA : Measurable a) (hB : Measurable b)
    (hx : Measurable x) :
    Measurable (fun t => data (ha t) (b t) (x t)) := by
  unfold data point
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)
  · have hi := (measurable_pi_apply i).comp hx.fst
    exact (hA.smul (hi.fst.sub hB)).prodMk
      ((hA.mul (measurable_subtypeVal.comp hi.snd.fst)).subtype_mk.prodMk hi.snd.snd)
  · have hi := (measurable_pi_apply i).comp hx.snd
    exact (hA.smul (hi.fst.sub hB)).prodMk
      ((hA.mul (measurable_subtypeVal.comp hi.snd)).subtype_mk)

theorem measurable_atNode (hB : 0 < B) (i : Node s) :
    Measurable (fun x : Drawing A B s => atNode hB x i) := by
  let a (x : Drawing A B s) := (diameter B x.val)⁻¹
  let b (x : Drawing A B s) := center x.val i
  have hx : Measurable (Subtype.val : Drawing A B s → Data s) := measurable_subtypeVal
  have hd : Measurable (diameter (s := s) B) :=
    Volume.measurable_diameter measurable_center (measurable_size B)
  have ha : Measurable a := hd.inv.comp hx
  have hb : Measurable b := ((measurable_pi_apply i).comp measurable_center).comp hx
  let hp (x : Drawing A B s) : 0 < a x := inv_pos.mpr (diameter_pos hB x.val i)
  have hf : Measurable (fun x : Drawing A B s => data (hp x) (b x) x.val) :=
    measurable_data (a := a) (b := b) hp ha hb hx
  exact hf.subtype_mk (h := fun x => valid_data (hp x) (b x) x.property)

theorem measurable_drawing (hB : 0 < B) : Measurable (drawing (A := A) (s := s) hB) := by
  rcases isEmpty_or_nonempty (Node s) with h | h
  · let _ : IsEmpty (Node s) := h
    rw [show drawing (A := A) (s := s) hB = id from funext (drawing_of_empty hB)]
    exact measurable_id
  · rw [show drawing (A := A) (s := s) hB = (fun x => atNode hB x (Classical.choice h)) from
      funext fun x => drawing_of_nonempty hB x h]
    exact measurable_atNode hB (Classical.choice h)

theorem measurable_graph (hB : 0 < B) : Measurable (graph (A := A) hB) := by
  refine Diagram.measurable_graph fun s => ?_
  have hm : Measurable (Sigma.mk s : Drawing A B s → Graph A B) :=
    fun U hU => (MeasurableSpace.measurableSet_iInf.mp hU) s
  exact hm.comp (measurable_drawing hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize
