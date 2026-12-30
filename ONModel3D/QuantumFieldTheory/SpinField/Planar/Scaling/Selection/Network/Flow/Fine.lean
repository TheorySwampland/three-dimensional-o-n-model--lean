module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! The tables over the diagrams all of whose units are powers of the period, at
one width, as a part of the tables over all diagrams and widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open Critical (Spacing)
open scoped Topology

namespace Frame

variable {κ : Type*} (F : Frame κ)

/-- All units of the diagram are powers of the period. -/
def Tuned (w : Family) : Prop := ∀ i, F.period^(F.octave (w.2 i).first) = (w.2 i).first

theorem measurableSet_tuned : MeasurableSet {w : Family | F.Tuned w} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h (i : Fin n) : MeasurableSet {x : Fin n → Item | F.period^(F.octave (x i).first) = (x i).first} := by
    have hf : Measurable fun x : Fin n → Item => (x i).first :=
      Item.measurable_first.comp (measurable_pi_apply i)
    exact measurableSet_eq_fun ((measurable_from_top (f := fun p : ℤ => F.period^p)).comp
      (F.measurable_octave.comp hf)) hf
  change MeasurableSet ((fun x : Fin n → Item => (⟨n,x⟩ : Family)) ⁻¹' {w : Family | F.Tuned w})
  have he : ((fun x : Fin n → Item => (⟨n,x⟩ : Family)) ⁻¹' {w : Family | F.Tuned w}) =
      ⋂ i, {x | F.period^(F.octave (x i).first) = (x i).first} := by
    ext x
    simp only [mem_iInter]
    rfl
  rw [he]
  exact .iInter h

/-- The labels of the final table. -/
abbrev Tone := {w : Index F.protect F.ratio.val F.period // F.Tuned w.val}

/-- The size of a label. -/
def size (w : F.Tone) : ℝ := expense F.ratio.val w.val.val.2

theorem size_nonneg (w : F.Tone) : 0 ≤ F.size w := zero_le_one.trans (expense_nonneg _ _)

theorem measurable_tone : Measurable F.size :=
  (measurable_size F.ratio.val).comp (measurable_subtypeVal.comp measurable_subtypeVal)

/-- The label of a table of all widths. -/
def lay (u : Width) (w : F.Tone) : Width × Index F.protect F.ratio.val F.period := (u,w.val)

theorem lay_injective (u : Width) : Function.Injective (F.lay u) := fun _ _ h =>
  Subtype.ext (congrArg Prod.snd h)

theorem lay_embedding (u : Width) : MeasurableEmbedding (F.lay u) := by
  have h : MeasurableSet {w : Index F.protect F.ratio.val F.period | F.Tuned w.val} :=
    measurable_subtypeVal F.measurableSet_tuned
  refine ⟨F.lay_injective u,measurable_const.prodMk measurable_subtypeVal,fun {s} hs => ?_⟩
  have he : F.lay u '' s = ({u} : Set Width) ×ˢ (Subtype.val '' s) := by
    ext ⟨v,w⟩
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(congrArg Prod.fst h).symm,x,hx,congrArg Prod.snd h⟩
    · rintro ⟨hv,x,hx,h⟩
      exact ⟨x,hx,Prod.ext (show u = v from hv.symm) h⟩
  rw [he]
  exact (show MeasurableSet ({u} : Set Width) from trivial).prod
    ((MeasurableEmbedding.subtypeVal h).measurableSet_image.mpr hs)

/-- Put a table of one width into a table of all widths. -/
def inject (u : Width) : Table.Map F.Tone →L[ℝ] F.Tables :=
  have hb (x : Table.Map F.Tone) (q) : ‖Function.extend (F.lay u) x 0 q‖ ≤ ‖x‖ := by
    by_cases h : ∃ w, F.lay u w = q
    · obtain ⟨w,rfl⟩ := h
      rw [(F.lay_injective u).extend_apply]
      exact Table.norm_eval_le x w
    · rw [Function.extend_apply' _ _ _ h]
      change ‖(0:ℝ)‖ ≤ _
      rw [norm_zero]
      exact norm_nonneg x
  LinearMap.mkContinuous
    { toFun := fun x => Table.ofBound (Function.extend (F.lay u) x 0)
        ((F.lay_embedding u).measurable_extend (Table.measurable x) measurable_const) ‖x‖ (hb x)
      map_add' := fun x y => by
        ext q
        change Function.extend (F.lay u) (fun w => x w + y w) 0 q =
          Function.extend (F.lay u) x 0 q + Function.extend (F.lay u) y 0 q
        by_cases h : ∃ w, F.lay u w = q
        · obtain ⟨w,rfl⟩ := h
          simp only [(F.lay_injective u).extend_apply]
        · simp only [Function.extend_apply' _ _ _ h]
          exact (add_zero (0:ℝ)).symm
      map_smul' := fun a x => by
        ext q
        change Function.extend (F.lay u) (fun w => a * x w) 0 q = a * Function.extend (F.lay u) x 0 q
        by_cases h : ∃ w, F.lay u w = q
        · obtain ⟨w,rfl⟩ := h
          simp only [(F.lay_injective u).extend_apply]
        · simp only [Function.extend_apply' _ _ _ h]
          exact (mul_zero a).symm } 1 fun x => by
    rw [one_mul]
    exact (Table.norm_le (norm_nonneg x)).mpr (hb x)

theorem inject_apply (u : Width) (x : Table.Map F.Tone) (w : F.Tone) :
    F.inject u x (u,w.val) = x w := (F.lay_injective u).extend_apply _ _ w

theorem inject_other (u : Width) (x : Table.Map F.Tone)
    {q : Width × Index F.protect F.ratio.val F.period} (h : ¬ ∃ w, F.lay u w = q) :
    F.inject u x q = 0 := Function.extend_apply' _ _ _ h

theorem inject_norm (u : Width) : ‖F.inject u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    refine (Table.norm_le (norm_nonneg x)).mpr fun q => ?_
    by_cases h : ∃ w, F.lay u w = q
    · obtain ⟨w,rfl⟩ := h
      change ‖F.inject u x (u,w.val)‖ ≤ _
      rw [F.inject_apply]
      exact Table.norm_eval_le x w
    · rw [F.inject_other u x h,norm_zero]
      exact norm_nonneg x

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
