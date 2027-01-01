module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Source

/-! Move each selected source subset by the cube action. The order
of the chosen factors on the two sides can be unrelated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V) {w : V}
    (hw : ∀ i j, Paired θ g (S.column i w) (S.column j w))
    (e : X.image (site g.1) = Y)

include hw e

theorem chosen {l : ℕ} (hx : X.card = l) (hy : Y.card = l) :
    Paired θ g (S.chosen X l hx (fun _ => w)) (S.chosen Y l hy (fun _ => w)) := by
  cases l with
  | zero => exact product_source S hw e _ _
  | succ l =>
    cases l with
    | zero =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp hx
      have he : Y = {site g.1 x} := e.symm.trans (image_singleton ..)
      clear e
      subst Y
      rw [← S.seed_exact,← S.seed_exact,S.seed_singleton,S.seed_singleton]
      exact place_source S hw x
    | succ l => exact product_source S hw e _ _

theorem source (l : ℕ) : Related θ g (S.seed X l (fun _ => w)) (S.seed Y l (fun _ => w)) := by
  rw [Source.seed,Source.seed,_root_.sum_apply,_root_.sum_apply]
  conv_rhs => rw [← Equiv.sum_comp (subsets e l)]
  refine related_sum fun i _ => ?_
  have hx := mem_powersetCard.mp i.property
  have hy := mem_powersetCard.mp ((subsets e l) i).property
  exact deposit_related hx.1 hy.1 rfl (chosen S hw rfl hx.2 hy.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
