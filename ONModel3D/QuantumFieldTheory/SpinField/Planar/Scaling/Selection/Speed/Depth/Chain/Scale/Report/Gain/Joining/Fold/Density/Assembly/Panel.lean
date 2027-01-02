module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Margin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Use a common volume bound to control translated inputs and their true conditional projections. -/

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

open Potential.Posterior (Envelope)
variable {Z : ℝ}

theorem packet_size (hh : Homogeneous (q s i)) (hr : 0 < r) (hZ : 0 ≤ Z)
    (hv : Potential.Posterior.Envelope (q s i) k (need k r) Z (v₀ h)) (hn : n ≤ combine u m) :
    Potential.Posterior.Envelope (q s i) k (need k r) (size (volume m u) Z)
      (bank hκ hq V s x i n h) := by
  have hk := enough k r
  refine (Spread.measure p₀ hh (by omega : 0 < need k r)
    (show n+h ≤ n+h from le_rfl) hv).mono le_rfl le_rfl ?_
  exact (mul_le_mul_of_nonneg_right (count hn) hZ).trans
    (le_add_of_nonneg_left zero_le_one)

theorem project (hu : Limit (q s i) (q s (i+1)) k (2*r) B R₀)
    {f : Word A n → Direction} (hf : Potential.Posterior.Envelope (q s i) k (need k r) D f)
    (hn : n ≤ N) :
    Potential.Posterior.Envelope (q s (i+1)) k (2*r) (B*D)
      (projection hc p₀ y hn f) := by
  have hk := enough k r
  rw [← projection_eq]
  exact hu ((hf.lifted _).mono le_rfl (by omega) le_rfl)

theorem cotangent (hr : 0 < r) (hh : Homogeneous (q s i))
    (hZ : 0 ≤ Z) (hN : N ≤ u) (hs : Space P m M h N)
    (hu : Limit (q s i) (q s (i+1)) k (2*r) B R₀)
    (hv : Potential.Posterior.Envelope (q s i) k (need k r) Z (v₀ h)) :
    Potential.Posterior.Envelope (q s i) k (2*r) (size (volume m u) Z) V₀ ∧
    Potential.Posterior.Envelope (q s (i+1)) k r (B*size (volume m u) Z)
      (projection hc p₀ y hs.large V₀) := by
  have hk := enough k r
  have hb := packet_size hκ hq V s x i hh hr hZ hv
    (((Nat.le_add_right ..).trans hs.large).trans (hN.trans (le_combine u m)))
  exact ⟨hb.mono le_rfl (by omega) le_rfl,
    (project hκ hq s i hc y hu hb hs.large).mono le_rfl (by omega) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
