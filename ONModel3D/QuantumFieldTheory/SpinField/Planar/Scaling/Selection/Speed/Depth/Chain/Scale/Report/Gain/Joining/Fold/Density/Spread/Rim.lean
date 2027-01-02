module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Guard

/-! The discarded centers form one admissible exterior function on the true fine table. -/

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

def rim (hw : combine M m ≤ w) (h : w+r ≤ N) (g : Word A r → Direction) :=
  packet h g - packet ((Nat.add_le_add_right hw r).trans h) g

include hp in
theorem edge (hh : Homogeneous p) (hk : 0 < k)
    (hw : combine M m ≤ w) (h : w+r ≤ N) {g : Word A r → Direction}
    (hv : Potential.Posterior.Envelope p d k E g) :
    Potential.Posterior.Envelope p d k
      ((box w).card*E+(box (combine M m)).card*E) (rim hw h g) :=
  Estimate.diff hk (measure hp hh hk h hv)
    (measure hp hh hk ((Nat.add_le_add_right hw r).trans h) hv)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem outside (hw : combine M m ≤ w) (hr : 2*r ≤ M) (h : w+r ≤ combine N m)
    (g : Word A r → Direction) (j : ℕ) :
    Far.Away m N M (fun u => coeff j (rim hw h g u)) :=
  remote hw hr h g j

include hz in
theorem remove (hr : r ≤ combine N m/16) (hw : combine M m ≤ 3*combine N m/4)
    (hk : 0 < k) (hh : Homogeneous p) (T : Laws A X S)
    (hu : Limit p z d (2*k) B F)
    (h₀ : Potential.Posterior.Envelope p d (2*(2*(2*(2*k)))) E
      (v (combine N m/16) - Potential.Posterior.crop hr (v r)))
    {f : Word A (combine N m) → Direction}
    (hf : Potential.Posterior.Envelope p d (2*(2*(2*(2*k)))) D f)
    (h₁ : Potential.Posterior.Envelope z d k L
      (covariance hc hp y N (rim hw ((Nat.add_le_add_left hr _).trans (fits _)) (v r)) f)) :
    Potential.Posterior.Envelope z d k
      (Estimate.charge d B*((box (3*combine N m/4)).card*E)*D+L)
      (covariance hc hp y N (Backward.total (point hκ (hq s) (V s x) (T s x) i)
          (combine N m)) f -
        covariance hc hp y N (packet ((Nat.add_le_add_right hw r).trans
          ((Nat.add_le_add_left hr _).trans (fits _))) (v r)) f) := by
  have h₂ := Estimate.marked hc hp hz y hk hu (shrink hp hh (by omega) (fits _) hr h₀) hf
  rw [Estimate.change] at h₂
  rw [rim,Estimate.change] at h₁
  have he := Estimate.plus hk h₂ h₁
  rwa [sub_add_sub_cancel,← total_eq hκ hq V T] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
