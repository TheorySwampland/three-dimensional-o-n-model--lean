module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Excise

/-! # Moving an interior word

On returning to the unit ball, a translation is divided by the
physical radius. The additional omitted point moves to the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace regionSpace_mono raw_mem)

open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open Stress.Shear.Net.Window (unit_support unitTest unit_interior)

theorem unplace (Δ : ℝ) (R : Spacing) (u : Point 2) {a : Block}
    (ha : Within (({y | Critical.Interaction.radius y < R.val} \ {0}) \ {-u}) a) :
    ∃ b : Block, Window.Interior b ∧ (∀ i, -(R.val⁻¹ • u) ∉ tsupport ⇑(b.f i)) ∧
      b.place Δ R 0 = a := by
  refine ⟨a.map (unitTest Δ R 0),unit_interior Δ a ?_,?_,Window.unplace ..⟩
  · intro i
    refine ⟨(ha i).1,fun h => ((ha i).2 h).1.2 rfl,fun y hy => ?_⟩
    rw [sub_zero]
    exact ((ha i).2 hy).1.1
  intro i hi
  have he := (ha i).2 (unit_support Δ R 0 _ hi)
  apply he.2
  change R.val • -(R.val⁻¹ • u) + 0 = -u
  rw [smul_neg,smul_inv_smul₀ R.property.ne',add_zero]

theorem push (Δ : ℝ) (R : Spacing) (u : Point 2) (b : Block) :
    (b.place Δ R 0).map (SchwartzMap.compSubConstCLM ℝ u) =
      (b.map (SchwartzMap.compSubConstCLM ℝ (R.val⁻¹ • u))).place Δ R 0 := by
  have he : (SchwartzMap.compSubConstCLM ℝ u) ∘ (placeTest Δ R 0 ∘ b.f) =
      placeTest Δ R 0 ∘ (SchwartzMap.compSubConstCLM ℝ (R.val⁻¹ • u) ∘ b.f) := by
    funext i
    apply SchwartzMap.ext
    intro y
    change placeTest Δ R 0 (b.f i) (y-u) =
      placeTest Δ R 0 (SchwartzMap.compSubConstCLM ℝ (R.val⁻¹ • u) (b.f i)) y
    rw [placeTest_apply,placeTest_apply,sub_zero,sub_zero,map_sub]
    rfl
  simp only [Block.place,Block.map,he]

private theorem unit_place (Δ : ℝ) (R : Spacing) (b : Block) :
    (b.place Δ R 0).map (unitTest Δ R 0) = b := by
  have he : unitTest Δ R 0 ∘ (placeTest Δ R 0 ∘ b.f) = b.f := by
    funext i
    apply SchwartzMap.ext
    intro y
    rw [Function.comp_apply,Function.comp_apply,Window.unit_apply,
      Stress.Multiple.Expansion.Window.placeTest_image,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos R.property _).ne']
  simp only [Block.place,Block.map,he]

theorem push_interior (Δ : ℝ) (R : Spacing) (u : Point 2) {b : Block}
    (h : Within ({y | Critical.Interaction.radius (y + u) < R.val} \ {-u}) (b.place Δ R 0)) :
    Window.Interior (b.map (SchwartzMap.compSubConstCLM ℝ (R.val⁻¹ • u))) := by
  let c := b.map (SchwartzMap.compSubConstCLM ℝ (R.val⁻¹ • u))
  have he : c.place Δ R 0 = (b.place Δ R 0).map (SchwartzMap.compSubConstCLM ℝ u) :=
    (push Δ R u b).symm
  change Window.Interior c
  rw [← unit_place Δ R c,he]
  refine unit_interior Δ _ fun i => ?_
  let f := (b.place Δ R 0).f i
  have hs : tsupport ⇑(SchwartzMap.compSubConstCLM ℝ u f) ⊆
      (fun y => y-u) ⁻¹' tsupport ⇑f :=
    tsupport_comp_subset_preimage ⇑f (continuous_id.sub continuous_const)
  refine ⟨(h i).1.comp_homeomorph (Homeomorph.subRight u),?_,?_⟩
  · intro hi
    exact ((h i).2 (hs hi)).2 (zero_sub u)
  intro y hy
  have hr : Critical.Interaction.radius (y-u+u) < R.val := ((h i).2 (hs hy)).1
  rwa [sub_add_cancel,← sub_zero y] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
