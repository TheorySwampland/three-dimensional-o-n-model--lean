module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Labelled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Trajectory

/-! Reserve the price before taking the common neighborhood. An analytic
trajectory and the moving background then use the same initial layer. -/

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

variable {q K : ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000

def Realized (D : ℝ) (hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q)
    (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K) (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → L₀ →L[ℝ] E₀) (U : A → E₀) (W : ℝ → A → E₀) (K₁ K₂ α : ℝ) : Prop :=
  let L := allowance θ (K₁+K₂)
  let o := I.system C L g.geometry.positive.le
  ∃ R > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ v Y,
    Trajectory X₀ z g o hp curve R (Acceleration.rate (B^(a+n)) D d) t v Y ∧
    Reading X₀ z g o curve (q := q) (n := n) t v Y ∧
    (∀ x, v x = v 0) ∧ (∀ x word, tilt X₀ z v x word = tilt X₀ z v 0 word) ∧
    (∀ l, Y l ∈ Bundle.homogeneous X₀.F u r (q^2)) ∧
    Rows (Euclidean.source X₀ z g) (along J) (fun _ => U) (fun _ => W t) K₁ K₂ t ∧
    Labelled A g.room H (q^2) α
      (budget A (Start.factor o.bound (θ.val-η.val)) (max 1 R) * ‖t‖) (Y 0)
      (I.entries C L (Euclidean.source X₀ z g) J U (W t) t v)

theorem coherent (w : Lag.Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D) :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (K K₁ K₂ α : ℝ) (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
        (curve : ℝ → Table.Map X₀.F.Tone), curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      ∀ (J : A → L₀ →L[ℝ] E₀) (U : A → E₀) (W : ℝ → A → E₀),
        (∀ᶠ t in 𝓝 (0:ℝ), Rows (Euclidean.source X₀ z g) (along J)
          (fun _ => U) (fun _ => W t) K₁ K₂ t) →
        Realized X₀ z g D hp I curve J U W K₁ K₂ α := by
  filter_upwards [realize X₀ z g w hd A] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro K K₁ K₂ α I curve h₀ ha J U W rows
  obtain ⟨R,hR,ht⟩ := hq K K₁ K₂ α I curve h₀ ha
  refine ⟨R,hR,?_⟩
  filter_upwards [ht,rows] with t h₁ h₂
  obtain ⟨v,Y,ht,hr,hv,he,hy,hf⟩ := h₁
  have hs := hf (along J) (fun _ => U) (fun _ => W t) h₂
  exact ⟨v,Y,ht,hr,hv,he,hy,h₂,fun X hx => (hs X hx).1,fun X hx => (hs X hx).2,
    fun e hx hy => I.entries_slide _ _ _ J U (W t) t v hv e hx hy⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
