module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Split the two copies before sampling the sites. Every assignment
uses the same occurrence order, so the identities hold for an arbitrary
function of the two or four resulting lists. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica (tags)
open Replica.Probe (assign)
open Replica.Free (Dose)
open Cloud (sample)
open Terminal (sum_assign_cons sum_assign_nil tags_cons)

private noncomputable def splitTags {I : Type} (p : List I) (H : List I → List I → ℝ) :=
  ∑ σ, H (tags true (assign p σ)) (tags false (assign p σ))

private theorem split_cons {I : Type} (i : I) (p : List I) (H : List I → List I → ℝ) :
    splitTags (i :: p) H =
      splitTags p (fun x y => H x (i :: y)) + splitTags p (fun x y => H (i :: x) y) := by
  unfold splitTags
  rw [sum_assign_cons i p (fun a => H (tags true a) (tags false a))]
  simp only [tags_cons, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]

private theorem split_nil {I : Type} (H : List I → List I → ℝ) : splitTags [] H = H [] [] :=
  sum_assign_nil (fun a => H (tags true a) (tags false a))

private theorem sum_split (w : Dose) (P : List Dose) (H : Site → List Dose → List Dose → ℝ) :
    Cloud.sum w (fun i => splitTags P (fun X Y => H i X Y)) =
      splitTags P (fun X Y => Cloud.sum w (fun i => H i X Y)) :=
  Cloud.sum_finsetSum w Finset.univ
    (fun σ i => H i (tags true (assign P σ)) (tags false (assign P σ)))

private theorem sum_sample (w : Dose) (P : List Dose) (H : Site → List Site → ℝ) :
    Cloud.sum w (fun i => sample P (fun p => H i p)) =
      sample P (fun p => Cloud.sum w (fun i => H i p)) := by
  simpa only [Cloud.sum_draw] using Cloud.sum_comm w (Cloud.draw P) H

private theorem sample_split (P : List Dose) (H : List Site → List Site → ℝ) :
    sample P (fun p => splitTags p H) =
      splitTags P (fun X Y => sample X (fun x => sample Y (H x))) := by
  induction P generalizing H with
  | nil => simp only [sample, split_nil]
  | cons w P ih =>
    rw [sample, split_cons]
    simp_rw [split_cons, Cloud.sample_add, ih]
    rw [Cloud.sum_add_fun, sum_split, sum_split]
    refine congrArg₂ (· + ·) (congrArg (splitTags P) ?_) rfl
    funext X Y
    exact sum_sample w X (fun i x => sample Y (fun y => H x (i :: y)))

theorem sample_tags (P : List Dose) (H : List Site → List Site → ℝ) :
    sample P (fun p => ∑ σ, H (tags true (assign p σ)) (tags false (assign p σ))) =
      ∑ σ, sample (tags true (assign P σ)) fun x =>
        sample (tags false (assign P σ)) fun y => H x y :=
  sample_split P H

private theorem commute {I : Type} (P : List Dose) (q : List I)
    (H : List Site → List I → List I → ℝ) :
    sample P (fun p => splitTags q (fun x y => H p x y)) =
      splitTags q (fun x y => sample P (fun p => H p x y)) :=
  Cloud.sample_sum P Finset.univ
    (fun σ p => H p (tags true (assign q σ)) (tags false (assign q σ)))

theorem sample_tags_pair (P N : List Dose) (H : List Site → List Site → List Site → List Site → ℝ) :
    exterior P N (fun p q => ∑ σ, ∑ τ,
      H (tags true (assign p σ)) (tags true (assign q τ))
        (tags false (assign p σ)) (tags false (assign q τ))) =
      ∑ σ, ∑ τ, sample (tags true (assign P σ)) fun x =>
        sample (tags true (assign N τ)) fun y =>
          sample (tags false (assign P σ)) fun u =>
            sample (tags false (assign N τ)) fun v => H x y u v := by
  change sample P (fun p => sample N (fun q =>
    splitTags p (fun x u => splitTags q (fun y v => H x y u v)))) = _
  simp_rw [commute N, sample_split, commute]
  unfold splitTags
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  apply congrArg (sample _)
  funext x
  exact Cloud.sample_comm _ _ (fun u y => sample (tags false (assign N τ)) (H x y u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
