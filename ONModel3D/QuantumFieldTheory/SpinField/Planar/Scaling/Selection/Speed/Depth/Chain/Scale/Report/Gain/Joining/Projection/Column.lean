module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Against
import UniqueCFT.Lattice.Report.Energy
import UniqueCFT.Lattice.Report.Bayes

/-! The initial alphabet may differ from the reported one.
Finite-column predictions are contractions for every block width,
including width one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Meet.Restart.Layer (translate)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n N : ℕ} {i : Site} {p : Letters A} {q : Letters B}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {H : Word A m → Law B} {V : Hilbert p} {Y : Hilbert q}

/-- One column of a finite prediction of the fine vector. -/
def column (hp : ∀ S x, 0 < entries p S x)
    (H : Word A m → Law B) (V : Hilbert p) (n : ℕ) (y : Word B n) : ℝ :=
  ((blockTable p hp m n).posterior (batch H) y).mean fun x =>
    (Hilbert.sample p hp).average (box (combine n m)) ((group A n m).symm x) V

theorem lift_contraction (hr : Tile.Reports hp hq H) (g : Word B n → ℝ) :
    ‖coarseTest p H g‖ ≤ ‖(Hilbert.tests q).expand (box n) g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine ((Hilbert.sample p hp).norm_expand _ (lifted H g)).le.trans (le_trans ?_
    ((Hilbert.sample q hq).norm_expand _ g).symm.le)
  change (Meet.Taylor.table p hp (box (combine n m))).mean (fun x => lifted H g x ^ 2) ≤
    (Meet.Taylor.table q hq (box n)).mean (fun y => g y ^ 2)
  rw [← hr n,Law.bind_mean,← (block_image p hp m n).mean]
  exact Law.mean_mono _ fun _ => Law.square_mean_le _ g

theorem column_pair (hr : Tile.Reports hp hq H) (V : Hilbert p) (g : Word B n → ℝ) :
    ⟪(Hilbert.tests q).expand (box n) g,(Hilbert.tests q).expand (box n) (column hp H V n)⟫ =
      ⟪coarseTest p H g,V⟫ := by
  rw [Contact.expand_pair]
  refine Eq.trans ?_ ((Hilbert.sample p hp).test_inner _ (lifted H g) V).symm
  change (Meet.Taylor.table q hq (box n)).mean (fun y => g y * column hp H V n y) = _
  rw [← hr n]
  unfold column
  rw [Law.disintegrate,← (block_image p hp m n).mean]
  unfold Law.mean
  refine sum_congr rfl fun x _ => ?_
  change entries p _ x * ((Hilbert.sample p hp).average (box (combine n m))
    ((group A n m).symm (group A n m x)) V * lifted H g x) = _
  rw [Equiv.symm_apply_apply,← mul_assoc,mul_comm]

theorem column_bound (hr : Tile.Reports hp hq H) (V : Hilbert p) (n : ℕ) :
    ‖(Hilbert.tests q).expand (box n) (column hp H V n)‖ ≤ ‖V‖ := by
  let g := column hp H V n
  let Z := (Hilbert.tests q).expand (box n) g
  rcases (norm_nonneg Z).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (norm_nonneg V)
  apply le_of_mul_le_mul_left _ hz
  rw [← sq,← real_inner_self_eq_norm_sq,column_pair hr V g]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (lift_contraction hr g) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
