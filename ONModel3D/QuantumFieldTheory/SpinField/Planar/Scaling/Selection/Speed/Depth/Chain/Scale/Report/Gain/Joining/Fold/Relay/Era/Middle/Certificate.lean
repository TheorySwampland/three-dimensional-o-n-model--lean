module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Row

/-! Use the actual fine measurement even when the insertion is far from the original center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Clock (Fund Budget)
open Relay.Live (half resolved spend)
open Relay.Trace.Marker (Row)
open Relay.Record (tolerance)
open Relay.Relative (Certificate Accuracy)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {α : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}

variable {hi : i ≤ n} {g₀ : Readout A ℝ m N j ρ}
    (u : Row (half a) hν h hi α Q lab E s x k Z G β σ H A₂ g₀)

theorem accuracy (hm : Measured α ν Q)
    (hZ : 1 ≤ Z) (hz : Z ≤ D₀) (hg : G ≤ D₀)
    (hL : (B:ℝ)^n ≤ R.val*width L)
    (he : (half a).η + tolerance F r i G β ≤ a.η) :
    let t := wall L B R r i
    Accuracy ν α (Stress.Fixed.Construction.Mesh.Root.Block.center 0 L p) (Short.inner hν R b.unit b.base b.left t)
      (Short.outer hν R b.unit b.base b.right t)
      (h.inside hi u.fine u.child) (h.outside hi u.fine u.child) (a.δ/2) := by
  have hd := resolved hm u.resolved u.first hL hg hz he
  exact Relative.recovered hd u.fine a.u.budget (hZ.trans hz) a.small.le
    a.u.replacement a.u.positive a.cost a.positive (half_pos a.slack.positive).le
    a.inside a.outside


variable {t : Budget a.u k l M σ} {hj : 1 ≤ j}
    {f₁ : ℕ → Readout A Direction m N j ρ} {g₁ : ℕ → Readout A ℝ m N j ρ}

local notation "fee₀" => t.fee (Arm.test σ k j) j hj

theorem certificate
    (c : Certificate fee₀ hν h α Q (fun i => Compare.lift (g i)) g e D n₀ θ A₀ C b₀ a.δ)
    (hu : ∀ i, ∀ hi : i ≤ n,
      ∃ u : Row (half a) hν h hi α Q lab E s x k Z G β σ H A₂ (g i),
        u.fine = f₁ i ∧ u.child = g₁ i)
    (hZ : 1 ≤ Z) (hz : Z ≤ D₀) (hG : 0 ≤ G) (hg : G ≤ D₀)
    (hL : (B:ℝ)^n ≤ R.val*width L) {d : ℕ} (hβ : 0 < β)
    (he : G * ((j:ℝ)^d)^(-β) ≤ a.η/2)
    (hl : ∀ i ≤ n, (j:ℝ)^d ≤ (Layout.level F.ratio r i).val) :
    Certificate fee₀ hν h α Q f₁ g₁ e D n₀ θ A₀ C b₀ a.δ := by
  refine ⟨c.measured,c.repeated,c.quiet,c.resolves,c.threshold,c.residual,c.budget,c.precision,
    c.first,c.second,c.stable,?_,c.shift,c.increase,c.nonneg,c.slack,c.negligible,c.height,?_⟩
  · intro i hi
    obtain ⟨u,hf,hc⟩ := hu i hi.le
    rw [← hf,← hc]
    exact u.measured.child
  intro i hi
  obtain ⟨u,hf,hc⟩ := hu i hi.le
  rw [← hf,← hc]
  exact accuracy (a := a) u c.measured hZ hz hg hL (spend a hG hβ hj he (hl i hi.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
