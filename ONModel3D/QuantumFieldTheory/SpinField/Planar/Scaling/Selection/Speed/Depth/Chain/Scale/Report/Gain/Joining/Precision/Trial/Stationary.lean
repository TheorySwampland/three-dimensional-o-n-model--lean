module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Column

/-! The very same menu forms the numerator and the denominator.
No price comparison is required outside the rectangular chart. -/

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

open Translation (Tilt Positive)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V : Finset Site} {Z : Tilt (Word A m)} {τ : ℝ}
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space X₀.F (r/2) r {0}) ℝ)
    (v : Sheet Site (low Q Δ p))

variable (hr : Rows (Euclidean.source X₀ z g) (along (letterColumn X₀ z K p₀ Q₀))
      (fun _ => U) (fun _ => W) K₁ K₂ t)
    (he : Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
      X₀ K Q₀ O U Z τ)
    (hf : ∀ x ∈ V, ∀ w, Chart.price Z τ x w = tilt X₀ z v x w)

include hr he hf

theorem stationary_chart (hp : Positive Z τ)
    (c : ℕ → Word A m → Law A) (l : ℕ)
    (f : Word A n → ℝ) (hv : box (window m n l) ⊆ V) :
    let G := fun (x : ↥V) (a : A) =>
        W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
          (fun _ => W) t x.val a (t,v)
    0 < Chart.valuation O G (fun _ => 1) ∧
      chart Z τ K id c l f = Chart.valuation O G (Chart.pull hv (frozen c f l)) /
        Chart.valuation O G (fun _ => 1) := by
  have hh := packet_represents X₀ z g K p₀ Q₀ O v hr he hf
  exact ⟨Chart.valuation_pos O K _ _ hp hh he.1,
    Chart.valuation_ratio O K _ _ hp hh he.1 c l f hv⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
