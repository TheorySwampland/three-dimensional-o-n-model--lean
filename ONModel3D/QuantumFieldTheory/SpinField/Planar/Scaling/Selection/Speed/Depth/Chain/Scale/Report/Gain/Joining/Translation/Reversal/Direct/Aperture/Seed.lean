module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Mark

/-! Start both calculations with the same microscopic columns. Their chosen products and the full set of initial activity labels commute with inclusion. -/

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

def restrictSource (T : Source G u r θ V) (h : r/2 ≤ u₁) : Source G u₁ r θ V :=
  ⟨T.pos,h,T.small,T.protect,T.column⟩

theorem chosen (hc : S.column = T.column)
    (hy : Y.card = l) (v : Fin l → V) :
    includeCell G r hu (Finset.Subset.refl Y) (S.chosen Y l hy v) = T.chosen Y l hy v := by
  have hh : Precision.Seed.tight S = Precision.Seed.tight T := by
    unfold Precision.Seed.tight
    rw [hc]
  rw [← Precision.Seed.tight_chosen S hy v,Precision.Seed.include_trans,hh]
  exact Precision.Seed.tight_chosen T hy v

theorem deposited (hx : Y ⊆ X) (x : Space G u₁ r Y) :
    enter G r X hu (embed G u₁ r X (Acceleration.Start.deposit G u₁ r hx x)) =
      embed G u r X (Acceleration.Start.deposit G u r hx
        (includeCell G r hu (Finset.Subset.refl Y) x)) := by
  simp only [enter,embed,Acceleration.Start.deposit,includeCell,N.reindex_comp]
  rfl

theorem seed (hc : S.column = T.column) (X : Finset Site)
    (l : ℕ) (v : Fin l → V) :
    embed G u r X (T.seed X l v) = enter G r X hu (embed G u₁ r X (S.seed X l v)) := by
  simp only [Source.seed,_root_.sum_apply,map_sum]
  refine sum_congr rfl fun Y _ => ?_
  let he := mem_powersetCard.mp Y.property
  have hh := deposited hu he.1 (S.chosen Y.val l he.2 v)
  rw [chosen hu hc] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
