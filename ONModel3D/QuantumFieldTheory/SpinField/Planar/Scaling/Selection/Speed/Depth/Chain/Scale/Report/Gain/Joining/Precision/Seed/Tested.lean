module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Letter

/-! Read the corrected row with an exterior test. Only the base letter and
the finite template pairings are needed to recover the privately marked tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable (K : Word A m → Law A) (p₀ : Law A)
    (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    {U W : A → Space X₀.F (r/2) r {0}} {K₁ K₂ t : ℝ}

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 700000 in
theorem letter_read
    (hr : Rows (Euclidean.source X₀ z g) (along (letterColumn X₀ z K p₀ Q₀))
      (fun _ => U) (fun _ => W) K₁ K₂ t)
    (O : E₀ →L[ℝ] ℝ)
    (hu : ∀ a, O (U a) = O (Lift.push K Q₀ a))
    (ho : ∀ d, ∑ w, O (Q₀ w) * s.weight r m j i b k (X₀.F.ends.inner d) w =
      O (Menu.clip (r/2) r (Menu.wordGraph h (X₀.F.ends.inner d) r m j i (s.vector j i b k))))
    (v : Sheet Site L₀) (x : Site) (a : A) :
    O (W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
      (fun _ => W) t x a (t,v)) =
        ∑ w, O (Q₀ w) * tilt X₀ z v x w * (K w).mass a := by
  have hx := z.test (fun w => O (Q₀ w)) O ho (v x)
  refine Eq.trans ?_ (reading K p₀ Q₀ z.Y.probe z.source O (v x) hx a)
  have h' := hr.unchanged x v a
  change W a + _ = U a + _ at h'
  rw [h',map_add,map_add,hu]
  rfl

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
