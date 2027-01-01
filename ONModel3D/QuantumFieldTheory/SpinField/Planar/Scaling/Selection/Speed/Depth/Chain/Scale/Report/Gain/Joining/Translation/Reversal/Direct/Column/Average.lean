module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Equivariant
import Mathlib.Tactic.Positivity

/-! Average the inverse over the exact finite word action to retain the signed spatial symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000



open Finset
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Acceleration.Bundle (Sheet)
open Shield.Zoom (Columns)
open Turn.Draw.Local (Panel)

variable (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    (R : Word A m → low Q Δ p)
    (Y : Panel X₀ z g o hp curve M P D)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}

open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Eliminate (bandTurn bandTurn_mul bandTurn_apply)
open Carrier.Spin (carryWord)
open Carrier.Tier (carry_mul)
open Turn (Paired)
variable (sp : Flow.Spectrum Q Δ) (ρ : Group3 →* Equiv.Perm A)
    (hz : Turn.Equivariant sp X₀ z ρ)
local notation "τ" => bandTurn sp.system sp.orthogonal

def average (w : Word A m) : low Q Δ p :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, τ g (R (carryWord ρ g⁻¹ m w))

omit [FiniteDimensional ℝ (low Q Δ p)] [Fintype A] in
theorem average_map (g : Group3) (w : Word A m) :
    τ g (average R sp ρ w) = average R sp ρ (carryWord ρ g m w) := by
  rw [average,average,map_smul,map_sum]
  refine congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_)
  change τ g (τ h (R (carryWord ρ h⁻¹ m w))) =
    τ (g*h) (R (carryWord ρ (g*h)⁻¹ m (carryWord ρ g m w)))
  rw [← bandTurn_mul,carry_mul,mul_inv_rev,inv_mul_cancel_right]

include hz in
theorem average_right (hR : Dual z.Y.probe R) : Dual z.Y.probe (average R sp ρ) := by
  intro x
  have hi (g : Group3) :
      ∑ w, z.Y.probe w x • τ g (R (carryWord ρ g⁻¹ m w)) = x := by
    refine Eq.trans ?_ (show τ g (τ g⁻¹ x) = x by
      rw [← bandTurn_mul,mul_inv_cancel]
      exact Subtype.ext (by rw [bandTurn_apply,map_one]; rfl))
    rw [← hR (τ g⁻¹ x),map_sum]
    refine Fintype.sum_equiv (carryWord ρ g⁻¹ m) _ _ (fun w => ?_)
    rw [map_smul,hz.probe]
  have ht (w : Word A m) : z.Y.probe w x • average R sp ρ w =
      (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, z.Y.probe w x • τ g (R (carryWord ρ g⁻¹ m w)) := by
    rw [average,smul_comm,smul_sum]
  simp only [ht]
  rw [← smul_sum,sum_comm]
  simp only [hi,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card Group3:ℝ) ≠ 0 by positivity),one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
