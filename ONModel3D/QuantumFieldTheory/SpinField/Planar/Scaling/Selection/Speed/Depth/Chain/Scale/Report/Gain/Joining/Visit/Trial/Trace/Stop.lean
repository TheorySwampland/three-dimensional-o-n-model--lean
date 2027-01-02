module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Trace.Stored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Stop.Reading

/-! Use the original table at the enlarged depth for both the polynomial and the measured branches of the stopping argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open PowerSeries (coeff)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {x : X}

open Fold.Lag.Axis (observable)
open Fold.Lag (insertMarked)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable [DecidableEq κ]
    {n₁ K₀ : ℕ} {δ α₀ : ℝ}
local notation "E₀" => fun s j u => insertMarked lab U s j u (V s j)
local notation "S₀" => Layout.domain m J

theorem Ready.stop
    (u : Ready a t hν e R ρ ψ g₀ ξ τ₀ hc γ q θ η hbase lab V z C J T N D n₀ L₀ Lmin Z G β H A₂ 1)
    (hq : ∀ hj : 1 ≤ J, Stop.Quote (t.fee (Arm.test σ k J) J hj)
      F m N K₀ J B σ α₀ (growth a.u) M)
    (hσ : 0 < σ) (hD : TreeJet.Layout.budget m N ≤ D)
    (hs : Range.Scope N K₀ n₁ J) (hF : F.period = (width m:ℝ)) (hB : F.ratio.val = (B:ℝ))
    (ha : Range.Available K N J B R ρ F b δ)
    (hb : Baseline U z.1 (-(z.2:ℤ))) (x : X) (hx : ‖x‖ ≤ 1) (y : X) (hy : ‖y‖ ≤ 1)
    (hp : Stop.Marks F K₀ n₁ J k α₀ (fun r w o => observable b E₀ z.1 z.2 r w x y o))
    {d : ℕ} (g : Placed m N J d p) (hl : 8*J^2 ≤ d) (hd : d ≤ width m * width m^n₁)
    (hz : StatisticalMechanics.move p (box (J^2)) ⊆ S₀) :
    let Q := table hb S₀ x
    let W := Potential.Posterior.crop (Nat.pow_le_pow_left u.support 2) (V z.1 z.2 x y)
    Reading hc Q u.sensor N k d p (exp ((growth a.u+2)*J)) (exp (-M*J)) (exp (6*α₀*J))
      (Relay.center Q ((Truncate.cut k (exp (σ*J)) ∘ W) ∘ crop hz)) := by
  have he := u.evidence hb x hx
  exact Stop.reading hc (hq u.schedule.timely.1) hσ hs hF hB ha
    (u.stored F δ hb x hx y hy) hp hD he.first he.inner g hl hd hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
