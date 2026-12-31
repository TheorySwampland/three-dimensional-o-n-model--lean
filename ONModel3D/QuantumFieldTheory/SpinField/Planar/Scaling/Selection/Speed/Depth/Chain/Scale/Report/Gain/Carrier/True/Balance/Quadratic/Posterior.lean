module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! On grouped words the private channel has the exact block marginal.
Its finite posterior reads the localization of the true block advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table kernel)
open Meet.Reading (Hilbert Sample)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route lo)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p q : Letters A} {r : Route A (Word A m)}

theorem block_output (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (N : ℕ) :
    (blockTable p hp m N).bind (batch r.kernel) = table q hq (box N) := by
  ext y
  rw [Law.bind_mass,← (block_image p hp m N).mean,hr]
  exact (Meet.Taylor.push (Meet.Terminal.support hc N) hp y).trans
    (congrArg (fun w => entries w (box N) y) ht)

theorem block_posterior (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp : ∀ S x, 0 < entries p S x) (F : Word (Word A m) N → ℝ) (y : Word A N) :
    ((blockTable p hp m N).posterior (batch r.kernel) y).mean F =
      ((table p hp (box (combine N m))).posterior (kernel (Meet.Terminal.support hc N)) y).mean
        (F ∘ group A N m) := by
  apply mul_left_cancel₀ (((blockTable p hp m N).bind (batch r.kernel)).positive y).ne'
  rw [Law.posterior_mean,Law.bind_mass,← (block_image p hp m N).mean,
    ← (block_image p hp m N).mean,hr]
  exact (Law.posterior_mean (table p hp (box (combine N m)))
    (kernel (Meet.Terminal.support hc N)) y (F ∘ group A N m)).symm

omit [Nonempty A] in
theorem expand_chunk (hh : Homogeneous p) (P : Precision) (f : ∀ i, Word A i → ℝ)
    (m : ℕ) (hs : s ≤ N) :
    (Hilbert.tests p).expand (box (combine N m))
      (placed (localBlock P m s f) N 0 ∘ group A N m) =
      blockSum hh m ((Hilbert.tests p).expand (box s) (trimmed P f s)) := by
  have hi : StatisticalMechanics.move 0 (box s) ⊆ box N := by
    rw [Tier.move_zero]
    exact Critical.Cut.box_subset hs
  have he : placed (localBlock P m s f) N 0 ∘ group A N m =
      ∑ u : ↥(box m), trimmed P f s ∘ crop (move_inside u.property
        (show m+s ≤ combine N m from (Nat.add_le_add_left hs _).trans (child_room m N))) := by
    funext x
    rw [Function.comp_apply,localBlock,placed_piece P f hi,Equiv.symm_apply_apply,Finset.sum_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [child,smul_zero,zero_add,cellValue,dite_eq_left
      (move_inside u.property ((Nat.add_le_add_left hs _).trans (child_room m N))),Function.comp_apply]
  rw [he,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
  exact sum_congr rfl fun u _ => by rw [Meet.Correction.expand_apply,expand_crop hh]

theorem predict_block (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (P : Precision) (f : ∀ i, Word A i → ℝ) (hs : s ≤ N) :
    lo hq N (advance hh hp ht ((Hilbert.tests p).expand (box s) (trimmed P f s))) =
      (Hilbert.tests q).expand (box N) fun y =>
        ((blockTable p hp m N).posterior (batch r.kernel) y).mean
          (placed (localBlock P m s f) N 0) := by
  rw [advance_apply,← expand_chunk hh P f m hs,lo,Sample.localize_apply,Sample.projection]
  refine congrArg _ (funext fun y => ?_)
  rw [block_posterior hr]
  exact (Meet.Taylor.actual_report (Hilbert.sample p hp) ht (Meet.Terminal.support hc N) y _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
