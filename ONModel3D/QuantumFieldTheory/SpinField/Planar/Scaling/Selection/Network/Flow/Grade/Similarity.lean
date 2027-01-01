module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Similar

/-! The collision convention is invariant under similarities. For separated words conformal covariance cancels the leg units. -/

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

open Mobius.Table (zoom value_stretch stretch value_isometry clean_monic Clean clean_push push_push)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Short.Free (placed placed_center)
open Matrix

theorem value_zoom (hK : (magneticExtension K).IsConformal (fun _ => δ))
    {U : Set (Point 2)} {x : Mobius.Table} (hx : x ∈ Clean U) (q : Sphere) :
    Mobius.Table.value K (zoom δ q.1 q.2.val x) = Mobius.Table.value K x := by
  have hi : Function.Injective fun v : Point 2 => q.2.val • v :=
    smul_right_injective _ q.2.property.ne'
  have hs : stretch δ q.2.val x ∈ Clean ((fun v => q.2.val • v) '' U) :=
    clean_push _ hi.injOn hx
  have hh := (value_isometry hK 1 (by simp) q.1 hs).trans (value_stretch hK q.2.property hx)
  rw [stretch,push_push] at hh
  simpa only [zoom,Function.comp_def,one_mulVec,add_comm _ q.1,mul_one] using hh

theorem law_similar (hK : (magneticExtension K).IsConformal (fun _ => δ)) :
    Similar (law K δ) := by
  refine Similar.of_single fun q m => ?_
  let v := Source.list id m
  have he : word ℝ v = AddMonoidAlgebra.single m 1 := by
    rw [Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id]
  rw [← affine_single,← he]
  have hp : affine ℝ q (word ℝ v) = word ℝ (placed q v) := by
    rw [affine_product]
    rfl
  have hi : Function.Injective (locations (placed q v)) ↔ Function.Injective (locations v) := by
    have eq (i j) : locations (placed q v) i = locations (placed q v) j ↔
        locations v i = locations v j := by
      rw [placed_center,placed_center,add_right_inj]
      exact (smul_right_injective _ q.2.property.ne').eq_iff
    exact ⟨fun h _ _ e => h ((eq _ _).mpr e),fun h _ _ e => h ((eq _ _).mp e)⟩
  rw [hp]
  change moment (law K δ) (placed q v) = moment (law K δ) v
  simp only [law_moment,hi]
  split
  · rename_i hv
    rw [← hp,encode_affine]
    apply value_zoom hK (U := Set.univ)
    rw [encode_monic]
    exact Submodule.smul_mem _ _ (clean_monic _ hv (fun _ => Set.mem_univ _))
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
