module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Seed

/-! The widened recipe retains every Taylor coefficient of the original calculation, with the same physical parameter and slot vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

def image (D : Bare G u₁ r X η θ B₁) (S : Source G u₁ r θ V) :
    Recipe V (N (Mark G u₁ r X)) (Space G u r X) where
  seed := (D.recipe S).seed
  run := (D.recipe S).run
  read n k := (includeCell G r hu (Finset.Subset.refl X)).comp ((D.recipe S).read n k)

theorem image_at (D : Bare G u₁ r X η θ B₁) (S : Source G u₁ r θ V)
    (n : ℕ) (t : ℝ) (v : V) :
    (image hu D S).series n (fun _ => (t,v)) =
      includeCell G r hu (Finset.Subset.refl X) ((D.recipe S).series n (fun _ => (t,v))) := by
  rw [Recipe.series_eval,Recipe.series_eval]
  simp only [image,ContinuousLinearMap.comp_apply,map_sum,map_smul]

variable {hu}

theorem Corresponds.embeds (h : Corresponds hu D Q) (hc : S.column = T.column) :
    Embeds (image hu D S) (Q.recipe T) (enter G r X hu) where
  seed := seed hu hc X
  relax := fun _ _ _ x => pass D Q hu _ x
  insert := fun _ _ hk => h.step hk
  read := by
    intro n j _ x
    simp only [Bare.recipe,image,ContinuousLinearMap.comp_apply,project_enter,
      Acceleration.Start.drop_include]

theorem Corresponds.series (h : Corresponds hu D Q) (hc : S.column = T.column)
    (hd : D.Located) (hq : Q.Located) (n : ℕ) (t : ℝ) (v : V) :
    (Q.unmarked.recipe T).series n (fun _ => (t,v)) =
      includeCell G r hu (Finset.Subset.refl X)
        ((D.unmarked.recipe S).series n (fun _ => (t,v))) := by
  rw [← (Bare.embeds Q T (Bare.agrees Q hq)).evaluate,
    (h.embeds hc).evaluate,image_at,
    (Bare.embeds D S (Bare.agrees D hd)).evaluate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
