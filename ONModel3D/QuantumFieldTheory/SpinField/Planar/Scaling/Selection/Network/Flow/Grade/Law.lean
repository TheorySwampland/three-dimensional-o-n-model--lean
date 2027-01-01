module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Origin

/-! The physical reading vanishes on colliding words. On separated words it is the ordinary kernel times the product of all leg units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical.Interaction (Kernel)
open Critical (Spacing)
open Mark
open Stress (magneticExtension)
open Letter.Period.Magnetic.Short (locations units)
open Letter.Period.Magnetic.Short.Free (pins encode_monic)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {w : Family}

def law (K : Kernel 2) (δ : ℝ) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  Speed.Depth.Radial.Magnetic.Word.Cut.Free.functional fun m : Multiset Leg =>
    if (m.map Prod.fst).toFinset.card = m.card then
      Mobius.Table.value K (Mark.encode δ (AddMonoidAlgebra.single m 1)) else 0

theorem word_pins (w : Family) : word ℝ w = AddMonoidAlgebra.single (pins w) 1 :=
  Speed.Depth.Radial.Magnetic.Word.Cut.Free.product ℝ
    (fun i => (w.2 i).pin) Finset.univ.val

theorem distinct_pins (w : Family) : (Multiset.map Prod.fst (pins w)).toFinset.card =
    (pins w).card ↔ Function.Injective (locations w) := by
  have he : (Multiset.map Prod.fst (pins w)).toFinset = Finset.univ.image (locations w) := by
    have ht (i) : (w.2 i).pin.1 = locations w i := by
      change (w.2 i).pin.1 = (w.2 i).center
      cases w.2 i <;> rfl
    ext v
    simp [pins,Function.comp_def,ht]
  have hc : (pins w).card = (Finset.univ : Finset (Fin w.1)).card := by
    rw [Letter.Period.Magnetic.Short.Free.pins_size,Finset.card_univ,Fintype.card_fin]
  rw [he,hc,Finset.card_image_iff,Finset.coe_univ,Set.injOn_univ]

theorem law_moment (K : Kernel 2) (δ : ℝ) (w : Family) :
    moment (law K δ) w = if Function.Injective (locations w)
      then Mobius.Table.value K (Mark.encode δ (word ℝ w)) else 0 := by
  rw [moment,word_pins,law,Speed.Depth.Radial.Magnetic.Word.Cut.Free.functional_single,
    one_mul]
  simp only [distinct_pins]

theorem law_agrees (K : Kernel 2) (δ : ℝ) : Agrees (law K δ) K δ := by
  intro y hy
  refine Submodule.span_induction (p := fun v _ => law K δ v = Mobius.Table.value K (encode δ v)) ?_
    (by rw [map_zero,map_zero,map_zero])
    (fun _ _ _ _ ha hb => by rw [map_add,map_add,map_add,ha,hb])
    (fun _ _ _ ha => by rw [map_smul,map_smul,map_smul,ha]) hy
  rintro _ ⟨w,hw,rfl⟩
  exact (law_moment K δ w).trans (ite_eq_left hw.2)

theorem law_entry (hK : (magneticExtension K).IsConformal (fun _ => δ)) (w : Family) :
    moment (law K δ) w = if Function.Injective (locations w)
      then units (fun x => x^δ) w * K w.1 (fun i => (w.2 i).pin.2.2) (locations w) else 0 := by
  rw [law_moment]
  split
  · rename_i h
    rw [encode_monic,map_smul,smul_eq_mul,Mobius.Table.value_monic (Mobius.Table.symmetric hK) _ h]
  rfl

theorem law_word (hK : (magneticExtension K).IsConformal (fun _ => δ)) (hw : Mark.Interior w) :
    moment (law K δ) w = (∏ i, (w.2 i).first^δ) *
      K w.1 (fun i => (w.2 i).color) (fun i => (w.2 i).center) := by
  have h : Function.Injective (locations w) := hw.2
  have he (x : Item) : x.pin.2.2 = x.color := by cases x <;> rfl
  rw [law_entry hK,ite_eq_left h]
  simp only [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
