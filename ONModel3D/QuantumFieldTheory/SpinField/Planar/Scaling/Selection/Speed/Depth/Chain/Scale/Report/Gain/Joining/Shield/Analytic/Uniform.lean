module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Seed
import Mathlib.Tactic.Positivity

/-! Choose an activation radius before the zone and its marked positions. The common constant covers the untouched curves and the assigned graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Translation (Tilt)
open Translation.Interior.Leading (peel)
open Activation.Record (row unmarkedGraph wordSlope wordCharge wordCost singleRow)
open Shield.Zoom (Columns)
open Real (exp)
open Acceleration.Support (unit)

variable {A I Z κ : Type} [Fintype A] [MeasurableSpace A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a : Wide} {u r B C₁ K₁ : ℝ}
    (T : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r T.zone η θ B C₁ K₁)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (d : Record.Crops (record P) tracked (Label.start z,∅,unit F u r T.zone))
    {Y W U : Finset Site} {D R t : ℝ}

local notation "D₀" => Record.tighten (record P) ha hb

open Band (Motion)

variable [Nonempty A] {V : Finset Site} {χ ξ : Wide} {L v : ℝ}
    (p₀ : ↥V → Z) (hχ : a.val ≤ χ.val) (hξ : ξ.val ≤ a.val)
    (Q : Kernels ↥V Z F u r T.zone η θ B C₁ K₁)
    (d₀ : Record.Crops (record Q) tracked (Label.start z,∅,unit F u r T.zone))
    (y₀ : ℝ → ∀ i : ↥V, Space F v r {i.val})
    (hy : ∀ i, Nonempty (Motion K L (fun t => y₀ t i)))

def common (B K₁ : ℝ) (a : Wide) (K : ℝ) :=
  let R := Acceleration.Start.factor (B+K₁) (θ.val-a.val)
  max K ((2*(2*(exp (4*R) * wordCost b₀^2 * (2*R))))^2)

omit [MeasurableSpace A] [Nonempty A] in
theorem common_one (B K₁ : ℝ) (a : Wide) (hK : 1 ≤ K) :
    1 ≤ common b₀ B K₁ a K :=
  hK.trans (le_max_left ..)

local notation "L₀" => common b₀ B K₁ a K

include d₀ hy in
theorem uniform (hW : W ⊆ T.zone) (hT : T.Disk R D)
    (hs : 0 < s) (hs' : s ≤ R) (ht : L₀*s ≤ 1/2) (hK : 1 ≤ K)
    {p : ℕ} (hp : V.card ≤ p) (u₁ : ℝ) :
    Admits s (8*exp θ.val*(4*K)^p * (letterRate A D*L₀)^W.card)
      (fun t => Entry.seed p₀ hχ hξ T b₀ z Q ha hb y₀ u₁ t W) := by
  have hk : K ≤ L₀ := le_max_left ..
  have hg : growth T b₀ Q ha hb ≤ L₀ := le_max_right ..
  rw [mul_comm] at ht
  have h₁ := (mul_le_mul_of_nonneg_left hg hs.le).trans ht
  have h₂ := (mul_le_mul_of_nonneg_left hk hs.le).trans ht
  refine (seed T b₀ z ha hb p₀ hχ hξ Q d₀ y₀ hy hW hT hs hs' h₁ hK h₂ hp u₁).mono le_rfl ?_
  have hh := zero_le_one.trans (letterRate_one A D)
  have hu := zero_le_one.trans (growth_one T b₀ Q ha hb)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hh hu)
    (mul_le_mul_of_nonneg_left hg hh) _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
