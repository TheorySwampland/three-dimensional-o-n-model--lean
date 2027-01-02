module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Covariance

/-! Compare two truncation widths while keeping exactly the same centers and the same observation panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread

open Finset Reference
open WordJet (Direction)
open PowerSeries (coeff)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop block_place table_crop add_inside neg_inside)
open Actual.Update.Ring (combine_add moment_iff)
open Potential.Posterior (Envelope norm_sum)
open Potential.Cell (value)
open Actual.Jet (Fields Laws point)
open scoped Classical

variable {A X : Type} {w r n m M N : ℕ}

open Actual.Update.Power (Pair)
open Recovery.Layer.Band.Tree (le_combine)
open Backward (kernel covariance)
open Estimate (Limit)
open StatisticalMechanics (move)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ B D E L : ℝ} {k d u : ℕ} {p z : Letters A}
    {K : Channel (width m) A}
    {q : ℕ → ℕ → Letters A} {S : ℕ → ℕ}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (V : Fields X q)
    (s : ℕ) (x : X) (i : ℕ)
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hz : ∀ S x, 0 < entries z S x) (y : ℕ → Pair A u)

local notation "v" => value hκ hq V s x i
local notation "v'" => value hκ hq V s x (i+1)
local notation "F" => kernel hc hp y N

def bank (w r : ℕ) : Word A (w+r) → Direction :=
  packet le_rfl (v r)

theorem outer_bank (h : w+r ≤ N) :
    Potential.Posterior.crop h (bank hκ hq V s x i w r) = packet h (v r) := rfl

include hp in
theorem shrink (hh : Homogeneous p) (hk : 0 < k) (h : w+n ≤ N) (hr : r ≤ n)
    {f : Word A n → Direction} {g : Word A r → Direction}
    (hf : Potential.Posterior.Envelope p d k D (f - Potential.Posterior.crop hr g)) :
    Potential.Posterior.Envelope p d k ((box w).card*D)
      (packet h f - packet ((Nat.add_le_add_left hr w).trans h) g) := by
  rw [← lift_packet h hr,packet_sub]
  exact measure hp hh hk h hf

theorem chamber (h : M+M ≤ N) (hk : 0 < k) (c : Direction)
    (ht : ∀ a ∈ box M,
      ∀ hf : StatisticalMechanics.move (width m • a) (box (combine M m)) ⊆ box (combine N m),
      ∀ hg : StatisticalMechanics.move a (box M) ⊆ box N,
      Potential.Posterior.Envelope z d k D
        (F (Potential.Cell.block hκ hq V s x i m M ∘ crop hf) -
          (fun j => v' M (crop hg j)+c))) :
    Potential.Posterior.Envelope z d k ((box M).card*D)
      (F (packet (combine_add m h) (v M)) -
        (fun j => packet h (v' M) j + ∑ _ : ↥(box M), c)) := by
  let U (a : ↥(box M)) :=
    F (Potential.Cell.block hκ hq V s x i m M ∘
      crop (block_place (move_inside a.property h) m)) -
      (fun j => v' M (crop (move_inside a.property h) j)+c)
  have he : F (packet (combine_add m h) (v M)) -
      (fun j => packet h (v' M) j + ∑ _ : ↥(box M), c) = ∑ a, U a := by
    rw [packet_block hκ hq V s x i h,Estimate.sum]
    funext j
    simp only [U,Pi.sub_apply,packet,Finset.sum_apply,sum_sub_distrib,sum_add_distrib]
  rw [he]
  exact family hk U (fun a => ht a.val a.property _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
