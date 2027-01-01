module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Packing

/-! The logarithmic word length bound is independent of the depth multiplier and applies to every ready word, including all inverse entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {s : Shape} {B ε : ℝ} {x : Data s}
    {u v : Atom s} {w : Multiset (Atom s)}

theorem Safe.card {T : Type} [Fintype T] {f : Point 2 → T} (hw : Safe B ε x w)
    (hB : 0 < B) (he : 0 ≤ ε) (hf : Closes f ε) :
    w.card ≤ endpoints s + marks s * Fintype.card T := by
  let g : ↥w.toFinset → Leg s ⊕ (Mark s × T) :=
    fun a => key f a.val (hw.allowed _ (Multiset.mem_toFinset.mp a.property))
  have hg : Function.Injective g := by
    intro a b h
    by_contra hn
    have ha := hw.apart a.val (Multiset.mem_toFinset.mp a.property)
      b.val (Multiset.mem_toFinset.mp b.property) (fun e => hn (Subtype.ext e))
    exact distinct hf hB he _ _ ha h
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup hw.nodup,
    Fintype.card_sum,Fintype.card_prod,card_mark] at hc
  have hl : Fintype.card (Leg s) ≤ endpoints s := by
    change Fintype.card (Fin s.1) ≤ s.1 + s.2.1
    rw [Fintype.card_fin]
    exact Nat.le_add_right ..
  exact hc.trans (Nat.add_le_add hl le_rfl)

theorem length (he : 0 < ε) {κ : Type} [Fintype κ] (F : Flow.Frame κ) :
    ∃ L ≥ (1:ℝ), ∀ t : F.Tone, ∀ j w, Ready ε t j w → (w.card:ℝ) ≤ L * F.size t := by
  obtain ⟨T,hT,f,hf⟩ := net he
  let : Fintype T := hT
  refine ⟨1+Fintype.card T,le_add_of_nonneg_right (Nat.cast_nonneg _),fun t j w hw => ?_⟩
  have hh := hw.safe.card F.ratio.property he.le hf
  rw [Flow.endpoints_form,Flow.marks_form] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,add_mul,one_mul,mul_comm (Fintype.card T : ℝ)]
  exact add_le_add (Contact.endpoints t)
    (mul_le_mul_of_nonneg_right (Layer.count_le t) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
