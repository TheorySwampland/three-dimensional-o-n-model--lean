module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Diagram

/-! The center and dilation identities at a real arc point use its actual exponent, independently of the reference exponent on the template. -/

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

open Letter.Period.Magnetic.Short (lens lens_val)
open Letter.Period.Magnetic.Short.Free (join_location)
open Letter.Period.Magnetic.Print (similar_move)
open Slot (shrinkBy)

variable {L : Mark.Space ℝ →ₗ[ℝ] ℝ}

theorem leg (h : Agrees L K δ) (hw : Exterior w) (τ : Spacing) (i : Fin 2) :
    moment L (join w (leaf ((0,τ),i))) = τ.val^δ * moment L (join w (leaf (Frame.unit,i))) := by
  have ht (t : Spacing) : Interior (join w (leaf ((0,t),i))) := by
    refine ⟨hw.1.join (fun _ => rfl),?_⟩
    change Function.Injective (locations _)
    rw [join_location]
    exact Fin.append_injective_iff.mpr ⟨hw.2.1,fun j k _ => Subsingleton.elim (α := Fin 1) j k,
      fun j _ => hw.2.2 j⟩
  have he (t : Spacing) : moment L (join w (leaf ((0,t),i))) =
      Mobius.Table.value K (encode δ (word ℝ w) * fieldAt δ (0,t,i)) := by
    refine (h _ (Submodule.subset_span ⟨_,ht t,rfl⟩)).trans ?_
    rw [word_join,word_leaf,map_mul,encode_token]
  change _ = _ * moment L (join w (leaf ((0,Frame.unit.2),i)))
  rw [he,he,fieldAt,fieldAt,show Frame.unit.2.val = 1 from rfl,Real.one_rpow,one_smul,
    mul_smul_comm,map_smul,smul_eq_mul]

theorem law_center (K : Kernel 2) (δ : ℝ) (τ : Spacing) :
    Center (law K δ) τ (τ.val^(-δ)) := by
  intro O hO i
  rw [leg (law_agrees K δ) hO,Real.rpow_neg τ.property.le,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos τ.property δ).ne']

theorem law_dilates (hK : (magneticExtension K).IsConformal (fun _ => δ)) (B : Spacing) :
    Dilates (moment (law K δ)) B (B.val^(-δ)) := by
  constructor
  · intro n v _
    rw [moment,moment,← move_word,similar_move (law_similar hK)]
  intro n v hv i
  have he : shrinkBy (lens B n) (leaf (Frame.unit,i)) = leaf ((0,lens B n),i) := by
    refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
    refine congrArg Sum.inl (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
    · exact smul_zero _
    exact mul_one _
  rw [he,leg (law_agrees K δ) hv,lens_val,Real.rpow_neg B.property.le,
    ← Real.inv_rpow B.property.le,← Real.rpow_mul_natCast (inv_pos.mpr B.property).le,
    ← Real.rpow_natCast_mul (inv_pos.mpr B.property).le,mul_comm (n:ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
