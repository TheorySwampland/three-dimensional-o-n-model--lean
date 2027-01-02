module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
import Mathlib.Tactic.Positivity

/-! The three old-word comparisons and their uniform scope estimates apply to the same inserted arm. If the original word is empty, the joined observation is just the isolated arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Exterior.Measured
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}

open QFTInfra.Foundation (Point radius)
open Flow.Mark (Book Space)
open Limb.Match (Prices reserve placed attached)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ}
    {f : Flow.Family → Direction} {L : Space Direction →ₗ[Direction] Direction}
    {O : Multiset Flow.Mark.Leg → Prop} {v : Flow.Family} {Q m : ℕ}
    {t₀ : F.Tone} {z ξ : Point 2} {a j : ℤ} {E C : ℝ}

local notation "g" => (ξ,F.tone j)

theorem plain (hf : Flow.Fit F) (hp : v.1 ≠ 0 → ∃ t, Measure.Scope t₀ t z a v A)
    (hc : Flow.Room.Terminal F F.bound (v,g)) (hA : 2 ≤ A) (hB : reserve F*A ≤ B)
    (ha : |(a:ℝ)| ≤ A) (hj : |(j:ℝ)| ≤ A) (hm : (m:ℝ) ≤ A)
    (hz : radius (z + F.period^a • ξ - Limb.origin t₀) ≤ exp A)
    (hZ : 0 ≤ Z) (hε : E ≤ Z) (hH : 1 ≤ H) (h : Prices F b L k E f v g m)
    (hr : ∀ t : Flow.Family, (t.1 ≠ 0 → ∃ t', Measure.Scope t₀ t' z a t B) → testNorm k 1 (f t) ≤ H) :
    Readings F k Z H (v,g) m (Limb.observation b F L) f := by
  have h₀ := hε.trans (le_mul_of_one_le_left hZ hH)
  have hw : A ≤ B :=
    (le_mul_of_one_le_left (zero_le_two.trans hA) (Limb.Match.reserve_one F)).trans hB
  have hi i := placed hf hA hB ha hj hm hz i (hc.limb i m)
  refine ⟨⟨hr v ?_,h.old.trans h₀⟩,fun i => ⟨hr _ (hi i),(h.alone i).trans h₀⟩,
    fun i => ⟨hr _ ?_,(h.attach i).trans h₀⟩⟩
  · intro hv
    obtain ⟨t,ht⟩ := hp hv
    exact ⟨t,Limb.Match.widen ht hw⟩
  by_cases h' : v.1 = 0
  · rw [Flow.Joint.Density.vacant_eq h',Flow.Joint.Density.Annulus.vacant_join]
    exact hi i
  obtain ⟨t,ht⟩ := hp h'
  exact attached hf hA hB ha hj hm hz i ht (hc.joined i m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
