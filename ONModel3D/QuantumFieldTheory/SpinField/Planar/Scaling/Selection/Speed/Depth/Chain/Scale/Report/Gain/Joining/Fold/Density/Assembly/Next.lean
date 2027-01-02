module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Panel

/-! Change the transported test back to its true small-panel evolution using linearity of the complete centered discrepancy. -/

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
open Chain.Scale.Report.Gain.Carrier.Balance (block_place)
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

open PowerSeries (coeff)
open Density.Terminal (defect)
open Transition (Rate)
open Potential.Posterior (crop)
open Actual.Ancestor.Advance (panel_read)
open Backward (signed_read)
variable (F : Laws A X S)
    {H Z Y C τ ε O I : ℝ}

local notation "L₀" => panel_read hκ hq F s x i
local notation "L₁" => panel_read hκ hq F s x (i+1)
local notation "S₀" => signed_read T s x i
local notation "S₁" => signed_read T s x (i+1)
local notation "D₀" => defect hκ hq F T s x i
local notation "D₁" => defect hκ hq F T s x (i+1)

def Controlled (k r : ℕ) (O : ℝ) (hN : N ≤ S s) :=
  ∀ {g W : Word A N → Direction} {D E : ℝ}, 0 < D → 1 ≤ E →
    Potential.Posterior.Envelope (q s i) k r D g →
    Potential.Posterior.Envelope (q s i) k r E W →
    |coeff k (D₀ le_rfl hN g W)| ≤ O*D*E

theorem next (hn : n ≤ M) (hM : M ≤ N) (hN : N ≤ S s)
    (hO : Controlled hκ hq T s x i F k r O hN)
    (hI : 0 < I) (hE : 1 ≤ E)
    {f : Word A n → Direction} {g : Word A N → Direction} {W : Word A M → Direction}
    (hg : Potential.Posterior.Envelope (q s i) k r I (g - crop (hn.trans hM) f))
    (hW : Potential.Posterior.Envelope (q s i) k r E W) :
    |coeff k (D₀ le_rfl hN g (crop hM W)) -
      coeff k (D₀ hn (hM.trans hN) f W)| ≤ O*I*E := by
  rw [← Transition.extend hκ hq F T s x i hn hM hN,← map_sub,Transition.subtract]
  exact hO hI hE hg (hW.lifted hM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
