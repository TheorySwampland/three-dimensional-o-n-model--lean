module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Front

/-! Summing the first and last vertices on the original window identifies
the contribution from the visited prefix with the adaptive two-mark test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Prediction (observedSites)

variable {V : Annulus} {N i j : ℕ}

def prior (V : Annulus) (i j N : ℕ) :=
  ∑ x ∈ Contact.region V j, ∑ y ∈ Contact.region V j, ∑ e ∈ Contact.window j, front V i j N x y e

private theorem stage (V : Annulus) (i j : ℕ) (x : ↥(box N)) (s : ↥(box N) → ℝ) :
    (∑ y, (tube V i j s).indicator (fun y => mark V j y *
      beat (graph N) (ends j) x y s) y) * Z (graph N) s =
      ∑ y ∈ observedSites (box N) (Contact.region V j),
        ∑ b ∈ observedSites (box N) (box (2^j)), covered V i j x y b s := by
  rw [← Chosen.sum_weight,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Set.indicator_apply]
  by_cases hy : y ∈ tube V i j s
  · simp only [ite_eq_left hy,covered,beat,mark,ends,Chosen.sum_weight,Finset.sum_mul,mul_assoc]
  simp [hy,covered]

private theorem through (V : Annulus) (i j : ℕ) (a x : ↥(box N)) :
    act (bare (graph N) a x) (fun s =>
      (∑ y, (tube V i j s).indicator (fun y => mark V j y *
        beat (graph N) (ends j) x y s) y) * Z (graph N) s) 1 / Z (graph N) 1 =
      ∑ y ∈ observedSites (box N) (Contact.region V j),
        ∑ b ∈ observedSites (box N) (box (2^j)), front V i j N x.val y.val (a.val,b.val) := by
  let E := observedSites (box N) (box (2^j))
  have h (y : ↥(box N)) : Measurable fun s => ∑ b ∈ E, covered V i j x y b s :=
    Finset.measurable_sum E fun b _ => measurable_covered V i j x y b
  simp only [stage]
  rw [Marks.act_sum _ _ (fun y _ => h y),ENNReal.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Marks.act_sum _ _ (fun b _ => measurable_covered V i j x y b),ENNReal.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : x.val ∈ box N ∧ y.val ∈ box N ∧ a.val ∈ box N ∧ b.val ∈ box N :=
    ⟨x.property,y.property,a.property,b.property⟩
  rw [front,dite_eq_left he]

theorem prior_eq (i : ℕ) (hN : (V.C+2)*2^j ≤ N) :
    prior V i j N =
      part (graph N) (ends j) [mark V j] (mark V j) (ends j) (tube V i j) 1 := by
  have he : 2^j ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < V.C+2 by omega)).trans hN
  have hr : Contact.region V j ⊆ box N := Chosen.box_in hN
  unfold prior
  simp only [Chosen.site_sum hr,Chosen.window_sum he]
  rw [part,Long.Cone.Order.mass,Long.Cone.Order.start,walk_cons,walk_nil]
  simp only [hop,ends,mark,Chosen.sum_weight,ENNReal.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    (through V i j a x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
