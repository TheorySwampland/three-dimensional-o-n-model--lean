module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Amplitude

/-! At a sampled sequence keep both widenings and the ordinary arm from the analytic readout unchanged. This gives the pointwise condition for uniqueness of its Taylor coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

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
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

open Joint.Change (dual pairing)
open Critical.Interaction (OrthogonalLaw Kernel)
open Experiment.Price (rotate)
local notation "Z" => Table.Map t.frame.Tone
local notation "o" => t.result.table
local notation "P₀" => t.frame.slice t.gain.sheet η.width
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Grade.Fixed (spread)
open Acceleration.Start.Local (lifted amplitude amplitude_apply Coefficients)

include J in
theorem arms {I : Type*} {l₀ : Filter I} {z : I → ℝ} (hz : Tendsto z l₀ (𝓝[≠] 0))
    (h₀ : η.val ≤ μ.val) (hw : μ.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    {x : ℝ → Z} (hx : x 0 = P₀) (ha : AnalyticAt ℝ x 0)
    (hs : ∀ᶠ i in l₀, Sampled t η (x (z i))) (v : ℝ → Fin r → ℝ)
    {f : ℝ → Coefficients.Values X.F}
    (hf : ∀ b i, (f b).1 i = ∑ j,
      lifted (θ := θ) t.result.solution (spread sp e q)
        (t.frame.widen μ.val θ.val ∘ (t.frame.widen η.val μ.val ∘ (t.gain.down ∘ x)))
        v b j * X.F.ends.right j i) :
    ∀ᶠ i in l₀, ∃ b, Experiment.Price.Fixed X.F b ∧ (f (z i)).1 = amplitude X.F b := by
  let T := t.frame.widen μ.val θ.val ∘ t.frame.widen η.val μ.val
  have ht : Tendsto (T ∘ (x ∘ z)) l₀ (𝓝 (t.frame.slice t.gain.sheet θ.width)) := by
    have hu := ((t.frame.widen μ.val θ.val).continuous.comp
      (t.frame.widen η.val μ.val).continuous).continuousAt
      (x := x 0) |>.tendsto.comp (ha.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds))
    rw [Function.comp_apply,hx,t.frame.slice_widen (t.gain.steady t.result.solution.steady) _ _ h₀,
      t.frame.slice_widen (t.gain.steady t.result.solution.steady) _ _ hw] at hu
    exact hu
  filter_upwards [hs,ht.eventually
    (fixed_lift t (J.atWidth t.result.solution.steady θ hθ))] with i hi he
  refine ⟨lifted (θ := θ) t.result.solution (spread sp e q)
    (t.frame.widen μ.val θ.val ∘ (t.frame.widen η.val μ.val ∘ (t.gain.down ∘ x)))
    v (z i),?_,funext fun j => by rw [hf,amplitude_apply]⟩
  simp only [lifted,Function.comp_apply,← t.gain.down_widen h₀,← t.gain.down_widen hw]
  exact he (Sampled.widen t hw (Sampled.widen t h₀ hi)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
