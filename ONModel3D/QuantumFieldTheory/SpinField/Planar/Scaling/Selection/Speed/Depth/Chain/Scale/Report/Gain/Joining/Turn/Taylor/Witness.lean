module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Taylor.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Taylor.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Measured

/-! Real sampled curves yield the rotating trial with the original
period correction and the same marked column throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

variable {A : Type} [Fintype A] [MeasurableSpace A] {M : ℕ} {P₁ : ℝ} {m a j i b k ℓ n : ℕ} {H δ C T σ D : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
variable {I : Type*} {l₀ : Filter I} [l₀.NeBot] {b₀ : I → ℝ} {ρ : Group3 →* Equiv.Perm A}

theorem witness (ht : Tendsto b₀ l₀ (𝓝[≠] 0))
    (he : η.val ≤ μ.val) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {s : Acceleration.Menu.Signal A X.F u Δ σ}
    (z : Acceleration.Menu.Column (X.atWidth μ (hw.le.trans hθ)) s (X.atWidth θ hθ).h hw.le
      (Slot.scale X.F ℓ).val m j i 0 k C T)
    (g : Acceleration.Cluster.Scheme X.F u (Slot.scale X.F ℓ).val H δ m a)
    {K : Word A m → Law A} {U : Table.Map X.F.Tone → A → Slot.Mass X.F u}
    (hp : Priced (X.atWidth μ (hw.le.trans hθ)) z g n D hw K U)
    (hz : AnalyticPrice (X.atWidth μ (hw.le.trans hθ)) z g M n P₁ D hw K U)
    (hs : PairedSource sp (X.atWidth μ (hw.le.trans hθ)) z)
    (hr : Experiment.Price.Exact sp (X.atWidth μ (hw.le.trans hθ)) s (X.atWidth θ hθ).h hw.le z ρ)
    {x : ℝ → Table.Map t.frame.Tone}
    (h₀ : x 0 = t.frame.slice t.gain.sheet η.width) (hx : AnalyticAt ℝ x 0)
    (ha : ∀ᶠ i in l₀, Sampled t η (x (b₀ i)))
    {v : ℝ → Fin r → ℝ} (hv : AnalyticAt ℝ v 0) :
    let x₀ := t.frame.widen η.val μ.val ∘ (t.gain.down ∘ x)
    let y₀ := X.F.widen η.val μ.val ∘ (J.move ∘ x)
    ∃ f : ℝ → Coefficients.Values X.F,
      PeriodReadout t.result.solution (t.room X.h.lower X.h.upper hθ)
        (t.placement u X.h.lower) (Grade.Fixed.spread sp e q) X.F X.o t.gain.a
        (t.frame.widen μ.val θ.val ∘ x₀) (X.F.widen μ.val θ.val ∘ y₀) v f ∧
      Driven (X.atWidth μ (hw.le.trans hθ)) z g n D hw K U t.gain.one y₀ f ∧
      AnalyticDrive (X.atWidth μ (hw.le.trans hθ)) z g M n P₁ D hw K U t.gain.one y₀ f ∧
      SampledDrive (X.atWidth μ (hw.le.trans hθ)) z g ρ (fun b => Sampled t η (x b))
        M n P₁ D hw K U t.gain.one y₀ f := by
  obtain ⟨f,hf,hd,hc⟩ := widened t J he hw hθ z g hp hz h₀ hx hv
  refine ⟨f,hf,hd,hc,to_sampled _ z g ρ _ hc ?_⟩
  intro q₀ hp K₁ K₂ T₀ hT R s₀ center Y
  exact measured t J ht he hw hθ h₀ hx ha v hf.arm
    (Start.Local.mesh g (X.atWidth μ (hw.le.trans hθ)).h (X.atWidth μ (hw.le.trans hθ)).c hT)
    center (Precision.Seed.allowance θ (K₁+K₂)) z g hp hs hr Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
