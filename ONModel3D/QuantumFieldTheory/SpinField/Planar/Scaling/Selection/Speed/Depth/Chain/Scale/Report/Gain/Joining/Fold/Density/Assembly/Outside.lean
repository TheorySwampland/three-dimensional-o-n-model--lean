module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Screen
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! After completion of the marked covariance, only the exterior and the square-width observation tail remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly

open Finset Reference Filter
open Real (exp)
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Scope (volume volume_one count)
open scoped Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {k r m n N M h P u : ℕ}

open WordJet (Direction)
open Actual.Jet (point Fields Laws)
open Actual.Update.Power (Pair)
open Actual.Update.Ring (combine_mono combine_add)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop block_place)
open Backward (kernel covariance change)
open Potential.Posterior (projection projection_eq)
open Estimate (Limit)
open Scope (Space)
open Spread (bank packet)
open Meet.Reading (positive)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ B D E L J Q G : ℝ} {d : ℕ}
    {K : Channel (width m) A} {S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (V : Fields X q) (T : Laws A X S) (s : ℕ) (x : X) (i : ℕ)
    (hc : Meet.Mixing.Interior K) (y : ℕ → Pair A (S s))

local notation "p₀" => positive (hq s i) hκ
local notation "p₁" => positive (hq s (i+1)) hκ
local notation "R₀" => kernel hc p₀ y N
local notation "v₀" => Potential.Cell.value hκ hq V s x i
local notation "v₁" => Potential.Cell.value hκ hq V s x (i+1)
local notation "V₀" => bank hκ hq V s x i (combine M m) h
local notation "V₁" => bank hκ hq V s x (i+1) M h
local notation "Y₀" => point hκ (hq s) (V s x) (T s x) i

variable {H Z Y : ℝ}

set_option maxHeartbeats 1800000 in
theorem outside (hr : 0 < r) (hh : Homogeneous (q s i))
    (hB : 0 < B) (hE : 0 ≤ E) (hD : 0 < D) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hN : N ≤ u) (hs : Space P m M h N) (hm : 2*h ≤ M) (hn : n ≤ N)
    (ht : Far.margin k*n ≤ M)
    (hu : Limit (q s i) (q s (i+1)) k (2*r) B R₀)
    (hv : Potential.Posterior.Envelope (q s i) k (need k r) Y (v₀ h))
    (hf : Potential.Posterior.Envelope (q s i) k (need k r) E
      (v₀ (combine N m/16) - Potential.Posterior.crop hs.top (v₀ h)))
    {g : Word A n → Direction} (hg : Potential.Posterior.Envelope (q s i) k (need k r) D g)
    (hs' : Screen hκ hq s i hc y k r M N H Z) :
    Potential.Posterior.Envelope (q s (i+1)) k r (spill k (volume m u) Y Z B D E H)
      (change hc p₀ y Y₀ hn g -
        covariance hc p₀ y N (Potential.Posterior.crop (hs.large.trans (le_combine ..)) V₀)
          (Potential.Posterior.crop (hn.trans (le_combine ..)) g)) := by
  have hk := enough k r
  have hk' := far k r
  have hw := hs.outer
  let L := 3*combine N m/4
  have hL : L ≤ combine N m := by unfold L; omega
  have hp := (Nat.add_le_add_left hs.top L).trans (Spread.fits _)
  have h₀ := count (hL.trans (combine_mono m hN))
  have h₁ := count (hw.trans (hL.trans (combine_mono m hN)))
  have hQ := zero_le_one.trans (volume_one m u)
  have hx := zero_le_one.trans (size_one hQ hY)
  have h₃ : (box L).card*Y + (box (combine M m)).card*Y ≤ loose (volume m u) Y Z := by
    have h₄ : (volume m u)*Y ≤ size (volume m u) Y := le_add_of_nonneg_left zero_le_one
    exact add_le_add ((mul_le_mul_of_nonneg_right h₀ hY).trans
      (h₄.trans (le_add_of_nonneg_left hZ))) ((mul_le_mul_of_nonneg_right h₁ hY).trans h₄)
  have hy := Spread.edge p₀ hh (by omega : 0 < need k r) hw hp hv
  have ho := hs' hn ht (loose_one hQ hY hZ) ((le_add_of_nonneg_right hx).trans
    (le_add_of_nonneg_right hx)) hD (fun j _ => Spread.outside hw hm hp _ j)
    (hy.mono le_rfl hk' h₃) (hg.mono le_rfl hk' le_rfl)
  have hC := Scope.charge_pos k hB
  refine (Spread.remove hκ hq V s x i hc p₀ p₁ y hs.top hw hr hh T hu
    (hf.mono le_rfl hk le_rfl) ((hg.lifted (hn.trans (le_combine ..))).mono le_rfl hk le_rfl)
    ho).mono le_rfl le_rfl ?_
  unfold spill
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
