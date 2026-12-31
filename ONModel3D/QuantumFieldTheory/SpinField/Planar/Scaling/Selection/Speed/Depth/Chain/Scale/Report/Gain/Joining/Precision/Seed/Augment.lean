module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Offset

/-! The extra scalar is invisible to the source without letters.
Its jets agree at every input, before the summation in total
degree and without changing the width schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Source Insertion Operation Recipe)
open Finset

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (S : Source F u r θ V)

def augment : Source F u r θ (ℝ × V) where
  pos := S.pos
  lower := S.lower
  small := S.small
  protect := S.protect
  column x := (S.column x).comp (ContinuousLinearMap.snd ℝ ℝ V)

theorem augment_bound (x : Site) : ‖(augment S).column x‖ ≤ ‖S.column x‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

theorem augment_chosen (h : Y.card = l) (z : Fin l → ℝ × V) :
    (augment S).chosen Y l h z = S.chosen Y l h (Prod.snd ∘ z) := by
  cases l with
  | zero => rfl
  | succ k => cases k <;> rfl

theorem augment_seed (X : Finset Site) (v : ℝ × V) (l : ℕ) :
    (augment S).seed X l (fun _ => v) = S.seed X l (fun _ => v.2) := by
  rw [Source.seed,Source.seed,_root_.sum_apply,_root_.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  exact congrArg (Acceleration.Start.deposit F u r (mem_powersetCard.mp y.property).1)
    (augment_chosen S (mem_powersetCard.mp y.property).2 (fun _ => v))

theorem same_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Operation G) (P : V [×l]→L[ℝ] G) (Q : E [×l]→L[ℝ] G)
    (v : V) (w : E) (h : P (fun _ => v) = Q (fun _ => w)) (k m : ℕ) :
    D.jet P k m (fun _ => v) = D.jet Q k m (fun _ => w) := by
  induction k generalizing m with
  | zero =>
    simp only [Operation.jet]
    split
    · exact h
    · rfl
  | succ k ih =>
    rw [Operation.jet_successor,Operation.jet_successor]
    simp only [ih]

theorem augment_series (T : Insertion F u r X η θ B) (t : ℝ) (v : ℝ × V) (n : ℕ) :
    (T.recipe (augment S)).series n (fun _ => (t,v)) =
      (T.recipe S).series n (fun _ => (t,v.2)) := by
  rw [Recipe.series_eval,Recipe.series_eval]
  refine sum_congr rfl fun l _ => congrArg (fun z => t^(n-l) • z) ?_
  refine sum_congr rfl fun k _ => ?_
  simp only [Insertion.recipe]
  rw [same_jet _ _ _ _ _ (augment_seed S X v l)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
