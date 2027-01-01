module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Source

/-! Pair each microscopic factor with its own rotated position before taking the ordered product or the sum over source subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Slot (Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Calibration.Symmetry
open Support (Space Fiber)
open Acceleration.Bundle (Activity Sheet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X Y : Finset Site}
    {η θ : Wide} {g : Group3}
open Finset
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Start (Source)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    {w : V} (hw : ∀ i, Paired θ g (S.column i w) (S.column (site g.1 i) w))
    (e : X.image (site g.1) = Y)
include hw e

theorem product_at {l : ℕ} (f : Fin l ≃ ↥X) (f' : Fin l ≃ ↥Y) :
    Paired θ g (S.product f (fun _ => w)) (S.product f' (fun _ => w)) := by
  let σ := (f.trans (siteEquiv g e)).trans f'.symm
  have hh (i : Fin l) : (f' (σ i)).val = site g.1 (f i).val := by
    rw [show σ i = f'.symm (siteEquiv g e (f i)) from rfl,f'.apply_symm_apply]
    rfl
  have hm : Matches g σ (Start.layout F S.pos S.lower f) (Start.layout F S.pos S.lower f') := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change r • embed (f' (σ i)).val = point_linear g.1 (r • embed (f i).val)
    rw [hh,embed_site,map_smul,point_linear_apply]
  refine hm.product S.protect S.small (fun i => S.column (f i).val w)
    (fun j => S.column (f' j).val w) (fun i => ?_)
  rw [hh]
  exact hw _

theorem chosen_at {l : ℕ} (hx : X.card = l) (hy : Y.card = l) :
    Paired θ g (S.chosen X l hx (fun _ => w)) (S.chosen Y l hy (fun _ => w)) := by
  cases l with
  | zero => exact product_at S hw e _ _
  | succ l =>
    cases l with
    | zero =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp hx
      have he : Y = {site g.1 x} := e.symm.trans (image_singleton ..)
      clear e
      subst Y
      rw [← S.seed_exact,← S.seed_exact,S.seed_singleton,S.seed_singleton]
      exact ((hw x).move x).extend S.lower
    | succ l => exact product_at S hw e _ _

theorem source_at (l : ℕ) :
    Seed.Related θ g (S.seed X l (fun _ => w)) (S.seed Y l (fun _ => w)) := by
  rw [Source.seed,Source.seed,_root_.sum_apply,_root_.sum_apply]
  conv_rhs => rw [← Equiv.sum_comp (Seed.subsets e l)]
  refine Seed.related_sum fun i _ => ?_
  have hx := mem_powersetCard.mp i.property
  have hy := mem_powersetCard.mp ((Seed.subsets e l) i).property
  exact Seed.deposit_related hx.1 hy.1 rfl (chosen_at S hw rfl hx.2 hy.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
