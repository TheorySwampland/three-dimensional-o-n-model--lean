module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Tested

/-! A single family of exterior measurements tests all the rows
of the finite chart. Only the rectangular part of the price needs
to be the Euclidean tilt. -/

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

def Witness (U : A → E₀) (Z : Tilt (Word A m)) (τ : ℝ) : Prop :=
  (∀ x : ↥V → Word A m, O (fun i => Q₀ (x i)) = Chart.exposed Z τ V x) ∧
  (∀ (y : ↥V → E₀) (x : ↥V) (a : A), O.toContinuousLinearMap y x (U a) =
    O.toContinuousLinearMap y x (Lift.push K Q₀ a)) ∧
  ∀ (y : ↥V → E₀) (x : ↥V) d, ∑ w, O.toContinuousLinearMap y x (Q₀ w) *
      s.weight r m j i b k (X₀.F.ends.inner d) w =
    O.toContinuousLinearMap y x (Menu.clip (r/2) r
      (Menu.wordGraph h (X₀.F.ends.inner d) r m j i (s.vector j i b k)))

variable (hr : Rows (Euclidean.source X₀ z g) (along (letterColumn X₀ z K p₀ Q₀))
      (fun _ => U) (fun _ => W) K₁ K₂ t)
    (he : Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
      X₀ K Q₀ O U Z τ)
    (hf : ∀ x ∈ V, ∀ w, Chart.price Z τ x w = tilt X₀ z v x w)

include hr he hf

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem packet_represents :
    Chart.represents O K (fun _ => Q₀) (fun x => Chart.price Z τ x.val)
      (fun (x : ↥V) (a : A) =>
        W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
          (fun _ => W) t x.val a (t,v)) := by
  intro y x a
  simp only [hf x.val x.property]
  exact letter_read X₀ z g K p₀ Q₀ hr (O.toContinuousLinearMap y x)
    (he.2.1 y x) (he.2.2 y x) v x.val a

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
