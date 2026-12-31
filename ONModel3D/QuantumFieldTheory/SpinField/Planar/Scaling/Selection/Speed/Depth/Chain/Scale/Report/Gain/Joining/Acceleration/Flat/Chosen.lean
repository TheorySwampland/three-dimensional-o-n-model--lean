module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Covariant

/-! A selected set is translated in its own lexicographic
order. The singleton and empty conventions agree as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}
open Support (Carrier Fiber Space displace slide)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η θ : Wide} {B : ℝ} {k l m : ℕ} {X' Y' : Finset Site}
namespace Source

variable (S : Source F u r θ V) {w : V}
    (hw : ∀ i j, S.column i w = S.column j w)
include hw

theorem product_slide (e : Register.shift z X = Y) (f : Fin l ≃ ↥X) (g : Fin l ≃ ↥Y)
    (he : ∀ i, (g i).val = z + (f i).val) :
    S.product g (fun _ => w) = displace e (S.product f (fun _ => w)) := by
  let L := layout F S.pos S.lower f
  let R := layout F S.pos S.lower g
  have ha : Support.Layout.Aligned L R (fun _ => 0) z := by
    refine ⟨e,fun _ => Support.shift_zero {0},fun _ => rfl,fun i => ?_⟩
    change (1:ℝ) • (r • embed (0:Site)) + r • embed (g i).val = _
    rw [he,map_zero,smul_zero,smul_zero,zero_add,map_add,smul_add,add_comm]
    rfl
  have hs : (fun i => S.column (g i).val w) =
      (fun i => displace (ha.source i) (S.column (f i).val w)) := by
    funext i
    exact (hw _ _).trans (Support.displace_zero _).symm
  change R.product θ S.protect S.small (fun i => S.column (g i).val w) =
    displace e (L.product θ S.protect S.small (fun i => S.column (f i).val w))
  rw [hs]
  exact Support.Layout.product_slide L R _ ha _ _ _ _

theorem place_slide (z x : Site) :
    S.place (z+x) w = displace (Support.shift_one z x) (S.place x w) := by
  change Bundle.extend F r S.lower _ (move F (r/2) r (z+x) (S.column (z+x) w)) =
    displace _ (Bundle.extend F r S.lower _ (move F (r/2) r x (S.column x w)))
  rw [Bundle.displace_extend,Bundle.displace_move,hw (z+x) x]

theorem chosen_slide (e : Register.shift z X = Y) (h : X.card = l) (h' : Y.card = l) :
    S.chosen Y l h' (fun _ => w) = displace e (S.chosen X l h (fun _ => w)) := by
  cases l with
  | zero =>
    exact S.product_slide hw e (Finset.equivFinOfCardEq h).symm
      (Finset.equivFinOfCardEq h').symm (fun i => Fin.elim0 i)
  | succ l =>
    cases l with
    | zero =>
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
      have hy : {z+x} = Y := (Support.shift_one z x).symm.trans e
      subst hy
      rw [← S.seed_exact,← S.seed_exact,S.seed_singleton,S.seed_singleton]
      exact S.place_slide hw _ _
    | succ l =>
      exact S.product_slide hw e (Register.sorted X _ h) (Register.sorted Y _ h')
        (Register.sorted_shift h h' e)

end Source


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
