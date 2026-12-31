module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Sample

/-! Use an actual Taylor series for the ordinary part. Its price and radius
are fixed before the marked trial, including when other localized
contributions are supplied at the current parameter. -/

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

open Acceleration.Support (Fiber)
open Acceleration.Start.Local (Coefficients majorant)
open Acceleration.Start.Local.Coefficients (Values)
open scoped NNReal

variable {q b₀ T₀ v₀ : ℝ}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 950000

def Integrated (D : ℝ) (hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → L₀ →L[ℝ] E₀) (U : A → E₀) (W : ℝ → A → E₀) (K₁ K₂ : ℝ)
    (hw' : η.val < θ.val) (p₁ : Start.Local.Placement X₀.F (r*(1/2+δ)) r v₀ T₀ b₀)
    (f : ℝ → Values X₀.F) : Prop :=
  ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∀ α K : ℝ, ∃ R > (0:ℝ), ∃ R' > (0:ℝ),
    ∀ᶠ t in 𝓝 (0:ℝ), ‖t‖ < (s : ℝ) ∧ ∃ d₀ : Coefficients X₀.F M,
      d₀.Taylor f s t ∧
      let I := ordinary hw' p₁ d₀ H
      (∀ X (hx : Connected H X) (a : Wide) (w : Fiber X₀.F (r*(1/2+δ)) r X),
        HasSum (fun j => (-t)^j • (I.atSupport X hx).run a j w)
          ((p₁.signed X a (f 0).1 (f 0).2).run w)) ∧
      RealizedAt X₀ z g D hp I curve J U (W t) K₁ K₂ α R t ∧
      ∀ E : Rooted X₀.F (r*(1/2+δ)) r H η θ K,
        RealizedAt X₀ z g D hp (I.add E) curve J U (W t) K₁ K₂ α R' t

theorem integrate (D : ℝ) (hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → L₀ →L[ℝ] E₀) (U : A → E₀) (W : ℝ → A → E₀) (K₁ K₂ : ℝ)
    (hw' : η.val < θ.val) (p₁ : Start.Local.Placement X₀.F (r*(1/2+δ)) r v₀ T₀ b₀)
    (f : ℝ → Values X₀.F) (hf : AnalyticAt ℝ f 0)
    (ht : ∀ K α : ℝ, ∃ R > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ I : Rooted X₀.F (r*(1/2+δ)) r H η θ K,
        RealizedAt X₀ z g D hp I curve J U (W t) K₁ K₂ α R t) :
    Integrated X₀ z g D hp curve J U W K₁ K₂ hw' p₁ f := by
  obtain ⟨M,hM,s,hs,hc⟩ := Coefficients.moving f hf
  refine ⟨M,hM,s,hs,fun α K => ?_⟩
  let B₀ := majorant X₀.F T₀ b₀ r M
  obtain ⟨R,hR,hr⟩ := ht B₀ α
  obtain ⟨R',hR',hr'⟩ := ht (B₀+K) α
  refine ⟨R,hR,R',hR',?_⟩
  filter_upwards [hc,hr,hr'] with t ht ho he
  obtain ⟨ht,d₀,hd⟩ := ht
  let I := ordinary hw' p₁ d₀ H
  exact ⟨ht,d₀,hd,fun _ hx => ordinary_reverse hw' p₁ hd ht hx,
    ho I,fun E => he (I.add E)⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
