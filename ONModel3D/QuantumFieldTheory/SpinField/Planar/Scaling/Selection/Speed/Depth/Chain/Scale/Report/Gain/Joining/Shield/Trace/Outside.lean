module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Leg

/-! For an interior input all choices of a pre-existing leg lie in the retained region. Only genuinely new volume positions can survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

variable {Y : Finset Site} {hv : X ⊆ V}

theorem inspect_discard (hv : X ⊆ V) {S : Finset Site} (hs : S ⊆ X)
    (l : Label I Z) (f : Table.Map (State I Z F u r V)) (z : Site × Fiber F u r V)
    (hz : z.1 ∈ V) :
    inspect S l (discard X f) z =
      if z.1 ∈ X then 0 else inspect S l f z := by
  rw [inspect,inspect,N.pre_apply,N.pre_apply,N.pre_apply,N.pre_apply,discard_apply]
  have he : tracked (l,Bare.track S z) = insert z.1 S := by
    rw [tracked,sites,Bare.track,ite_eq_left hz]
    exact inter_eq_left.mpr (insert_subset hz (hs.trans hv))
  simp only [he,insert_subset_iff,hs,and_true]

theorem Aligned.discard {P : Bare F u r V η θ B} {Q : Bare F u r X η θ B}
    {hy : Y ⊆ X} (h : Aligned (hy.trans hv) hy P Q)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (j : ℕ)
    (w : Fiber F u r Y) (f : Table.Map (Site × Fiber F u r V))
    (hf : ∀ z, z.1 ∈ X → f z = 0) :
    N.eval _ (P.run a j (enlarge (hy.trans hv) w)) f = 0 := by
  exact (h a ha hb j w f 0 (fun z _ hz _ => hf _ hz)).trans (map_zero _)

theorem Collar.trans (h : Collar u r Y X) (hv : X ⊆ V) : Collar u r Y V :=
  fun x hx y hy => hv (h x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
