module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Compensated

/-! Both the real and the complex witnesses use the same
translated coefficient array and the same signed insertions. -/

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
open Acceleration.Euclidean (Trajectory Reading tilt Inputs Atlas Program)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted
variable {κ : Type} {η θ : Wide} {r u C : ℝ} {n : ℕ} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)



open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable {K : ℝ}
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → low Q Δ p →L[ℝ] Space X₀.F (r/2) r {0})
    (U : A → Space X₀.F (r/2) r {0}) (W : ℝ → A → Space X₀.F (r/2) r {0}) (K₁ K₂ α : ℝ)

local notation "L" => allowance θ (K₁+K₂)

local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 280000
set_option maxRecDepth 4096

open Acceleration.Start.Local (Coefficients majorant)
open Acceleration.Start.Local.Coefficients (Values)
open scoped NNReal

variable {b₀ T₀ v₀ c R : ℝ} {r₀ : ℝ≥0}
    (hw' : η.val < θ.val) (p₁ : Start.Local.Placement X₀.F (r*(1/2+δ)) r v₀ T₀ b₀)
    (hc : 1 ≤ c) {f : ℝ → Values X₀.F} (x : Acceleration.Taylor.Center f R r₀)
    (w : Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (rows : ∀ᶠ t in 𝓝 (0:ℝ), Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W t) K₁ K₂ t)

open Translation Reference Reflect.Readout Metric
variable [MeasurableSpace A]


def Charge (M : ℕ) (P D : ℝ) (f : ℝ → Values X₀.F) : Prop :=
  ∃ R ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∃ x : Acceleration.Taylor.Center f R s, ∀ α,
    UnitFamily X₀ z g hp curve J U W K₁ K₂ α hw' p₁ hc x M P D ∧
      ∀ K, MixedFamily X₀ z g hp curve J U W K₁ K₂ α hw' p₁ hc x M P D K

include hd h₀ ha rows in
theorem charge (hf : AnalyticAt ℝ f 0) :
    Charge X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc M P D f := by
  obtain ⟨R,hR,r₀,hr₀,⟨d₀⟩⟩ := Acceleration.Taylor.center f hf
  exact ⟨R,hR,r₀,hr₀,d₀,fun α =>
    ⟨unit_family X₀ z g hp curve J U W K₁ K₂ α hw' p₁ hc d₀ w hd h₀ ha rows,
      mixed_family X₀ z g hp curve J U W K₁ K₂ α hw' p₁ hc d₀ w hd h₀ ha rows⟩⟩

variable {X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc}

theorem Charge.compensated (h : Charge X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc M P D f) :
    Compensated X₀ z g hc D hp curve J U W K₁ K₂ hw' p₁ f := by
  obtain ⟨R,hR,r₀,hr₀,x,hx⟩ := h
  refine ⟨R,hR,r₀,hr₀,fun α K => ?_⟩
  obtain ⟨Y,hY,_⟩ := (hx α).1
  have he : ∃ L₁ > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ E : Rooted X₀.F (r*(1/2+δ)) r H η θ K,
      RealizedAt X₀ z g D hp ((discounted hw' p₁ hc (x.values t) H).add E) curve J U (W t) K₁ K₂ α L₁ t := by
    by_cases hn : Nonempty (Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    · obtain ⟨E⟩ := hn
      obtain ⟨Z,hZ,_⟩ := (hx α).2 K E
      exact ⟨Z.costBound,Z.cost_pos,hZ.mono fun _ ht E' => (ht E').1.realized⟩
    exact ⟨1,one_pos,.of_forall fun _ E => (hn ⟨E⟩).elim⟩
  obtain ⟨L₁,hL₁,he⟩ := he
  refine ⟨Y.costBound,Y.cost_pos,L₁,hL₁,?_⟩
  filter_upwards [x.near,hY,he] with t ht hv hu
  refine ⟨ht.1,x.values t,ht.2.2.1,?_,hv.1.realized,hu⟩
  intro X hx z w
  refine ⟨discounted_reverse hw' p₁ hc ht.2.2.1 ht.1 hx z w,?_⟩
  intro j
  rw [discounted_run]
  exact p₁.layer_intertwine hc (x.values t) z j w

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
