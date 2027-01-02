module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Trace.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Crop

/-! Return the physical threshold and the requested shell for all directions after fixing one actual sensor. -/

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

variable {c : Budget a.u k l 2 (σ/C)}

theorem Ready.result
    (u : Ready a c hν e R ρ ψ g₀ ξ τ₀ hc γ q (TreeJet.Transfer.ring hν).choose η
      hbase lab V z C (C*z.2) T N D n₀ L₀ Lmin Z G β H A₂ 1)
    (hq : ∀ hj : 1 ≤ C*z.2, Stop.Quote (c.fee (Arm.test (σ/C) k (C*z.2)) (C*z.2) hj)
      F m N K₀ (C*z.2) B (σ/C) (Request.gain α₀/C) (growth a.u) M)
    (hC : 1 ≤ C) (hσ : 0 < σ/C) (hM : 0 ≤ M)
    (hD : TreeJet.Layout.budget m N ≤ D) (hs : Range.Scope N K₀ n₁ (C*z.2))
    (hF : F.period = (width m:ℝ)) (hB : F.ratio.val = (B:ℝ))
    (ha : Range.Available K N (C*z.2) B R ρ F b δ)
    (hw : ∀ d, z.2^(4*N+8) ≤ d → 8*(C*z.2)^2 ≤ d)
    (hy : Request.Prices F b lab U V z.1 z.2 n₁ C k K₀ α₀) :
    Request.Result hν ψ g₀ ξ τ₀ hc γ q U V z.1 z.2 n₁ C N k Lmin σ α₀
      ((growth a.u+2)*C) M := by
  refine ⟨u.L,u.large,u.sensor,u.sample.ordinary.fine,u.first,?_⟩
  intro hb x hx Q
  refine ⟨u.measured hb x,?_⟩
  intro y hys p d hl hd g hv
  have ht := hw _ hl
  have hz := g.fits (g.initial_inside ht)
  exact Request.change hC hM (V z.1 z.2 x y) σ hz hv
    (u.stop hq hσ hD hs hF hB ha hb x hx y hys (hy x hx y hys) g ht hd hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
