module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word

/-! Append the single field edge to a zero-field bridge. Its rate
contributes one half. Its terminal holding integral is at least the
field clock times the original final vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open MeasureTheory NonGaussian NonGaussian.Bridge NonGaussian.Bridge.Chain
open scoped ENNReal

variable {V E : Type}

def extend (w : List V) : List (Option V) := w.map some ++ [none]

theorem extend_injective : Function.Injective (@extend V) := by
  intro u v h
  exact List.map_injective_iff.mpr (Option.some_injective V) (List.append_cancel_right h)

variable [Fintype V] [Fintype E] [DecidableEq V] (G : Bridge.Graph V E)

theorem rate_extend (a : V) (w : List V) :
    Chain.rate (added G (finish a w)) (some a) (extend w) =
      Chain.rate G a w * ENNReal.ofReal (1/2) := by
  induction w generalizing a with
  | nil =>
    simp only [finish_nil,extend,List.map_nil,List.nil_append,Chain.rate,jump,mul_one,one_mul]
  | cons j w ih =>
    rw [show extend (j::w) = some j :: extend w from rfl,finish_cons,Chain.rate,Chain.rate,ih,← mul_assoc]
    rw [added,Weak.ghost_jump]

theorem bare_extend (a b : V) (w : List V) :
    bare G a b w * ENNReal.ofReal (1/2) ≤
      bare (added G b) (some a) none (extend w) := by
  cases w with
  | nil => rw [bare,zero_mul]; exact zero_le
  | cons x w =>
    rw [bare]
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rw [show extend (x::w) = some x :: extend w from rfl,bare,
        ite_eq_left ⟨rfl,by rw [extend,finish_append,finish_cons,finish_nil]⟩,rate_extend]
    · rw [zero_mul]
      exact zero_le

theorem integrate_extend (q : V → ℝ) (t : ℝ) (b : V) (w : List V) :
    ENNReal.ofReal t * integrate w (Z G) q ≤
      integrate (extend w) (Z (added G b)) (table q t) := by
  rw [← integrate_smul w (measurable_Z G)]
  induction w generalizing q with
  | nil =>
    change ENNReal.ofReal t * Z G q ≤
      ∫⁻ s in Set.Ioo (0:ℝ) t, Z (added G b) (Function.update (table q t) none s)
    have he : (∫⁻ _ in Set.Ioo (0:ℝ) t, Z G q) = ENNReal.ofReal t * Z G q := by
      rw [setLIntegral_const,Real.volume_Ioo,sub_zero,mul_comm]
    rw [← he]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    have hu : Function.update (table q t) none s = table q s := by
      funext x
      cases x <;> simp [table]
    rw [hu]
    exact ENNReal.ofReal_le_ofReal (vacuum_le G q b hs.1.le)
  | cons x w ih =>
    rw [show extend (x::w) = some x :: extend w from rfl,integrate,integrate,primitive,primitive]
    refine setLIntegral_mono' measurableSet_Ioo fun s _ => ?_
    rw [table_update]
    exact ih _

theorem ordinary_extend (q : V → ℝ) {t : ℝ} (ht : 0 ≤ t) (a b : V) (w : List V) :
    ENNReal.ofReal (t/2) * (Z G q * ordinary G q a b w) ≤
      Z (added G b) (table q t) *
        ordinary (added G b) (table q t) (some a) none (extend w) := by
  rw [← bare_vacuum,← bare_vacuum]
  refine le_trans ?_ (mul_le_mul' (bare_extend G a b w) (integrate_extend G q t b w))
  rw [show t/2 = t*(1/2) by ring,ENNReal.ofReal_mul ht]
  exact le_of_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
