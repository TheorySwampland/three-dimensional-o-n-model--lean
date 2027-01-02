module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Shrink
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Transport the actual packet of width r to its parent, paying for enlarging the subtests only during this single transition. -/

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

include hz in
theorem transport (h : M+M ≤ N) (hr : r ≤ M) (hk : 0 < k)
    (hh : Homogeneous p) (hh' : Homogeneous z)
    (hu : Limit p z d k B F)
    (h₀ : Potential.Posterior.Envelope p d (2*(2*k)) E
      (v M - Potential.Posterior.crop hr (v r)))
    (h₁ : Potential.Posterior.Envelope z d k E
      (v' M - Potential.Posterior.crop hr (v' r)))
    (c : Direction) (ht : ∀ a ∈ box M,
      ∀ hf : StatisticalMechanics.move (width m • a) (box (combine M m)) ⊆ box (combine N m),
      ∀ hg : StatisticalMechanics.move a (box M) ⊆ box N,
      Potential.Posterior.Envelope z d k D
        (F (Potential.Cell.block hκ hq V s x i m M ∘ crop hf) -
          (fun j => v' M (crop hg j)+c))) :
    Potential.Posterior.Envelope z d k
      ((box M).card*D + B*((box (combine M m)).card*E) + (box M).card*E)
      (F (packet ((Nat.add_le_add_left hr _).trans (combine_add m h)) (v r)) -
        (fun j => packet ((Nat.add_le_add_left hr _).trans h) (v' r) j + ∑ _ : ↥(box M), c)) := by
  have h₂ := chamber hκ hq V s x i hc hp y h hk c ht
  have h₃ := hu (shrink hp hh (by positivity) (combine_add m h) hr h₀)
  rw [Estimate.minus] at h₃
  have h₄ := shrink hz hh' hk h hr h₁
  have he := Estimate.plus hk (Estimate.diff hk h₂ h₃) h₄
  have heq {X : Type} (a b c d : X → Direction) (z : Direction) :
      (a - (fun j => b j+z) - (a-c)) + (b-d) = c - (fun j => d j+z) := by
    funext j
    simp only [Pi.add_apply,Pi.sub_apply]
    abel
  rwa [heq] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
