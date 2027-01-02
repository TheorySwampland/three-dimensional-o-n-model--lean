module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Balance
import Mathlib.Tactic.GCongr

/-! Compare the projected fine packet with its parent packet modulo a single space-independent series. -/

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

local notation "τ" => StatisticalMechanics.move

set_option maxHeartbeats 1800000 in
theorem parent (hr : 0 < r) (hh : Homogeneous (q s i))
    (hh' : Homogeneous (q s (i+1)))
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hN : N ≤ u) (hs : Space P m M h N) (hm : h ≤ M)
    (hu : Limit (q s i) (q s (i+1)) k (2*r) B R₀)
    (hf : Potential.Posterior.Envelope (q s i) k (need k r) E
      (v₀ M - Potential.Posterior.crop hm (v₀ h)))
    (hg : Potential.Posterior.Envelope (q s (i+1)) k (need k r) E
      (v₁ M - Potential.Posterior.crop hm (v₁ h)))
    (c : Direction) (ht : ∀ a ∈ box M,
      ∀ hf : τ (width m • a) (box (combine M m)) ⊆ box (combine N m),
      ∀ hg : τ a (box M) ⊆ box N,
      Potential.Posterior.Envelope (q s (i+1)) k (2*r) J
        (R₀ (Potential.Cell.block hκ hq V s x i m M ∘ crop hf) -
          (fun j => v₁ M (crop hg j)+c))) :
    ∃ z, Potential.Posterior.Envelope (q s (i+1)) k (2*r) (carry (volume m u) B E J)
      (Transition.residual (projection hc p₀ y hs.large V₀)
        (Potential.Posterior.crop ((Nat.add_le_add_left hm M).trans hs.twice) V₁) z) := by
  have hk := enough k r
  have hM := (Nat.le_add_right M M).trans (hs.twice.trans hN)
  have h₀ := count (hM.trans (le_combine u m))
  have h₁ := count (combine_mono m hM)
  refine ⟨∑ _ : ↥(box M), c,?_⟩
  rw [← projection_eq]
  refine (Spread.transport hκ hq V s x i hc p₀ p₁ y hs.twice hm
    (by omega : 0 < 2*r) hh hh' hu (hf.mono le_rfl (by omega) le_rfl)
    (hg.mono le_rfl (by omega) le_rfl) c ht).mono le_rfl le_rfl ?_
  unfold carry
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
