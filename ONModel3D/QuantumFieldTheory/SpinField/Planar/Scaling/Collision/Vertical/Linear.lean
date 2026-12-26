module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window

/-! Evaluate a shared vertical insertion and its separated replacement
with the same linear form. Only the negative slot of the separated
word still samples the short window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Cloud (Stage atom tensor power insertAt)
open Replica.Free (Dose)

variable (f : Form)

theorem form_act {I : Type} (φ : I → Cloud.Vector) (v : I →₀ ℝ) :
    f (Cloud.act φ v) = Cloud.sum v (fun i => f (φ i)) := by
  simp only [Cloud.act, Cloud.sum, map_sum, map_smul, smul_eq_mul]

private theorem commute (P : List Dose) (v : Dose) (F : List Site → Site → ℝ) :
    Cloud.sample P (fun p => Cloud.sum v (F p)) =
      Cloud.sum v (fun i => Cloud.sample P (fun p => F p i)) := by
  simpa only [Cloud.sum_draw] using Cloud.sum_comm (Cloud.draw P) v F

private theorem tensor_left (P N Q R : List Dose) (v : Dose) :
    f (tensor P (v::N) Q R) = Cloud.sum v (fun i => f (tensor P (atom i::N) Q R)) := by
  simp only [tensor, form_act, Cloud.sum_draw, Cloud.sample, Cloud.sum_atom, commute]

private theorem tensor_right (P N Q R : List Dose) (v : Dose) :
    f (tensor P N Q (v::R)) = Cloud.sum v (fun i => f (tensor P N Q (atom i::R))) := by
  simp only [tensor, form_act, Cloud.sum_draw, Cloud.sample, Cloud.sum_atom, commute]

theorem pair_sum (o : Bool) (x u v : Dose) (i j : ℕ) :
    f (pair o x u v i j) = Cloud.sum v (fun l => f (pair o x u (atom l) i j)) := by
  cases o
  · exact tensor_left f (List.replicate i x) [] (u :: List.replicate j x) [] v
  · exact tensor_right f (u :: List.replicate j x) [] (List.replicate i x) [] v

theorem separate_sum (o : Bool) (x v : Dose) (i j : ℕ) :
    f (separate o x v i j) = Cloud.sum v (fun l => f (separate o x (atom l) i j)) :=
  pair_sum f o x x v i j

theorem raise_sum (v : Dose) (V : Cloud.Vector) :
    f (Cloud.raise v V) =
      Cloud.sum v (fun l => f (insertAt l true V) + f (insertAt l false V)) := by
  simp only [Cloud.raise, form_act, map_add]

theorem raise_split (x v : Dose) (i j : ℕ) :
    f (Cloud.raise v (power x i j)) -
      (f (separate false x v i j) + f (separate true x v j i)) =
      Cloud.sum v (fun l => f (splitDiff false x i j l)) +
      Cloud.sum v (fun l => f (splitDiff true x j i l)) := by
  rw [raise_sum, separate_sum f false x v, separate_sum f true x v]
  simp only [splitDiff, map_sub, core, Bool.false_eq_true, ↓reduceIte,
    Cloud.sum_sub_fun, Cloud.sum_add_fun]
  ring

theorem raise_mix_at (Γ : Ring.Gauge) (B : Finset ℝ) (a : Stage) (V : Cloud.Vector) :
    f (Cloud.raise (Lower.mixAt Γ B a) V) =
      Lower.mean B (fun r => f (Cloud.raise (Lower.shortAt Γ r a) V)) := by
  simp only [raise_sum, Lower.sum_mix_at]

theorem separate_mix_at (o : Bool) (x : Dose) (Γ : Ring.Gauge) (B : Finset ℝ) (a : Stage) (i j : ℕ) :
    f (separate o x (Lower.mixAt Γ B a) i j) =
      Lower.mean B (fun r => f (separate o x (Lower.shortAt Γ r a) i j)) := by
  rw [separate_sum, Lower.sum_mix_at]
  exact congrArg (Lower.mean B) (funext fun r => (separate_sum f o x (Lower.shortAt Γ r a) i j).symm)

theorem raise_mix (Δ : ℝ) (B : Finset ℝ) (a : Stage) (V : Cloud.Vector) :
    f (Cloud.raise (Lower.mix Δ B a) V) =
      Lower.mean B (fun r => f (Cloud.raise (Lower.short Δ r a) V)) :=
  raise_mix_at f (Ring.homogeneous Δ) B a V

theorem separate_mix (o : Bool) (x : Dose) (Δ : ℝ) (B : Finset ℝ) (a : Stage) (i j : ℕ) :
    f (separate o x (Lower.mix Δ B a) i j) =
      Lower.mean B (fun r => f (separate o x (Lower.short Δ r a) i j)) :=
  separate_mix_at f o x (Ring.homogeneous Δ) B a i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
