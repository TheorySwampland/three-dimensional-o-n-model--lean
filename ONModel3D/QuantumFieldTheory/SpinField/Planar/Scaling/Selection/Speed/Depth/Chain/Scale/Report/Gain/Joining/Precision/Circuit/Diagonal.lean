module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Origin

/-! The diagonal inverse jet preserves equality of the initial columns on the given support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Finset Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Seed (choice choice_singleton choice_product_eq assigned splitEquiv
  polynomial initial stamp Inputs jet row row_eval coeff augment augmented along)
open scoped Classical Topology

variable {κ A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Frame κ}
    {u r B t : ℝ} {η θ : Wide} {l : ℕ} {X Y : Finset Site}
    (S : Start.Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0})
    {v w : V}

theorem value_on {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (R : Start.Recipe V G E) (P : Inputs V G)
    (hv : ∀ l m, P l m (fun _ => v) = P l m (fun _ => w)) (t : ℝ) :
    Precision.Seed.value R P (t,v) = Precision.Seed.value R P (t,w) := by
  have he (n l k m : ℕ) :
      jet (R.run n) (P l) k m (fun _ => v) = jet (R.run n) (P l) k m (fun _ => w) := by
    induction k generalizing m with
    | zero => exact hv l m
    | succ k ih =>
      simp only [Precision.Seed.next,ih]
  refine tsum_congr fun n => ?_
  simp only [coeff,Precision.Seed.series,Start.collect_eval,row_eval,he]

theorem activity_on (D : Precision.Seed.Bare F u r X η θ B)
    (W : Site → A → Space F (r/2) r {0}) (t : ℝ)
    (hv : ∀ x ∈ X, ∀ a, J x a v = J x a w) :
    Precision.Seed.activity D S J U W t v = Precision.Seed.activity D S J U W t w := by
  funext c
  refine value_on (D.recipe (augment S)) (Precision.Seed.initial (augment S) (augmented J U W t) W c)
    (initial_on (augment S) (augmented J U W t) W c ?_) t
  intro x hx a
  simp only [augmented,Precision.Seed.correct_apply,hv x hx a]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
