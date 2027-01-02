module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Child

/-! Choose the two row constants on the actual private word and stationary grading before the program and its finite panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open scoped Topology
open Network.Eliminate (low)
open High (Supply)
open Menu (Column Signal)
open Slot (Mass scale)
open Precision.Seed
open Precision.Seed.Bare.Rooted (letterColumn strong_rows)
open Precision.Chart.Child (word)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η)
    {a m ℓ : ℕ} {H δ C σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X s h hw (scale X.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a)
    {Θ : Type} [Fintype Θ] {S : Step X.F u Δ σ m A Θ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X.F u}
    {U : Table.Map X.F.Tone → A → Mass X.F u}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1000000 in
theorem columns (hz : S.Branch (Letter.Period.Magnetic.Initial.Orbit.project ρ) Y U) (hη : S.η = θ)
    (hb : S.op.base = X.F.slice X.o θ.width) (hW : s.input b = U S.op.base)
    (K : Word A m → Law A) (p₀ : Law A)
    (curve : ℝ → Table.Map X.F.Tone) (h₀ : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0) :
    let Q₀ := word ℓ S.grading S.region.small S.protect θ (s.input b)
    let J := letterColumn X z K p₀ Q₀
    let V := fun i => Shrink.push ℓ S.region.small S.protect θ (s.input b i)
    let W := fun t i => Shrink.push ℓ S.region.small S.protect θ
      (U (X.F.widen η.val θ.val (curve t)) i)
    ∃ L > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), Rows (Euclidean.source X z g) (along J)
      (fun _ => V) (fun _ => W t) (rowPrice z.source J L) L t := by
  intro Q₀ J V W
  have he : X.F.widen η.val θ.val (curve 0) = S.op.base := by
    rw [h₀,hb]
    exact X.F.slice_widen X.stable η θ hw
  obtain ⟨L,hL,hr⟩ := strong_rows X z g hz hη hb K p₀ Q₀ curve h₀ ha
  have hv : W 0 = V := by
    unfold W V
    rw [he,hW]
  refine ⟨L,hL,?_⟩
  rw [← hv]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
