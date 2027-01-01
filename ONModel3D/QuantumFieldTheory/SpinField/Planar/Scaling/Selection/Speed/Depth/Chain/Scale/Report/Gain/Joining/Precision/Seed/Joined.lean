module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Repriced

/-! Use the period data of the ordinary frame at the strong width.
The compensated costs and the private letter array remain on the high
panel, with one analytic coefficient curve for all positional cutoffs. -/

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
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)

local notation "r" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial

open Acceleration.Start.Local (Repricing Coefficients lifted vacuumTerm)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {P₀ : Tuning κ} {N₀ : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {hw' : η.val < θ.val} {c : ℝ}
    {K : Word A m → Law A} {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

theorem Priced.periodic (h₀ : Priced X₀ z g n D hw' K U)
    (s₀ : F.Solvable ι P₀ N₀ o V) (data : s₀.PeriodData)
    (h₁ : Slot.Room F u θ (F.ratio.val^3)) (p₁ : Slot.Placement F u)
    (S : (ι → ℝ) →L[ℝ] κ → ℝ) (hc : 1 ≤ c)
    (e : Repricing F X₀.F c η o X₀.o x y)
    (v : ℝ → Fin N₀ → ℝ) (hv : AnalyticAt ℝ v 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ),
      Joint.Change.power s₀ θ (F.widen η.val θ.val (x t)) (v t) = v t) :
    let x' := F.widen η.val θ.val ∘ x
    let y' := X₀.F.widen η.val θ.val ∘ y
    let G := lifted (θ := θ) s₀ S x' v
    let W := fun t i => Shrink.push ℓ g.small g.protect θ (U (y' t) i)
    ∃ f : ℝ → Coefficients.Values X₀.F, AnalyticAt ℝ f 0 ∧
      (∀ t i, (f t).1 i = ∑ j, G t j * X₀.F.ends.right j i) ∧
      (∀ t, HasSum (fun l : ℕ => (c⁻¹)^l * vacuumTerm X₀.F (G t)
        (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o θ.width (y' t)) θ.width) l) (f t).2) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (f t).2 =
        Slot.pairing h₁.fit.one h₁.upper θ Flow.vacant o (x' t)
          (Joint.Change.localColumn s₀ h₁ p₁ S (x' t) (v t))) ∧
      ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
        ∀ (p₀ : Law A) (Q₀ : Word A m → E₀),
        let J := letterColumn X₀ z K p₀ Q₀
        ∃ L > (0:ℝ), ∀ (T₀ : ℝ) (hT : 1 ≤ T₀),
          Compensated X₀ z g hc D hp y J (W 0) W (rowPrice z.source J L) L hw'
            (Start.Local.mesh g X₀.h X₀.c hT) f := by
  intro x' y' G W
  have hstrong := e.widen s₀.steady X₀.stable hw'.le
  obtain ⟨f,hf,hA,hB,hV⟩ := hstrong.period_read s₀ h₁ p₁ S data v hv he
  refine ⟨f,hf,hA,hB,hV,?_⟩
  filter_upwards [h₀] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro p₀ Q₀ J
  obtain ⟨L,hL,hr⟩ := hq p₀ Q₀ y e.right e.second
  exact ⟨L,hL,fun T₀ hT => hr T₀ hT c hc f hf⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
