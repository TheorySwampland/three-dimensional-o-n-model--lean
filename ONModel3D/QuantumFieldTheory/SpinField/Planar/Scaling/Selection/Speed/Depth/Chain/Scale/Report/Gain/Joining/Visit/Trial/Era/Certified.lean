module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Return

/-! The two certificates use one direction and the same actual rows. Every insertion direction can be read on this fixed system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay.Record (Row signal)
open Relay.Epoch.Physical (Sample)
open Lag.Axis (scale field)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n L L₀ n₀ D d l k P s t₀ : ℕ} {R ρ : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C b₀ ε G Z D₀ σ β H A₂ τ ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}

structure Certified (a : Fund ν b D₀ A₀ C b₀ B) (t : Budget a.u k l 2 σ)
    (hν : IsFreeBoundaryState betaChi ν)
    (h : Context K N j B n 0 R ρ F b ε (scale F (0+n*F.long) j))
    (α : Sensor A 0 L) (e : OrthonormalBasis κ ℝ (low Λ b.base w))
    (hU : Baseline U s (-(j:ℤ))) (lab : Fin 2 → A → ℝ)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction) (x : X)
    (d D n₀ P : ℕ) (θ Z G β H A₂ τ : ℝ) (q₁ q₀ : Letters A) (hj : 1 ≤ j) where
  g : ℕ → Readout A ℝ m N j ρ
  f₁ : ℕ → Readout A Direction m N j ρ
  g₁ : ℕ → Readout A ℝ m N j ρ
  center : ‖(0:Site)‖ ≤ width m
  evidence : Epoch.Evidence K a.u D j k σ t.c A₂ (table (U := U) hU (Layout.domain m j) x)
  constant : Certificate (t.fee (Arm.test σ k j) j hj) hν h α
    (table (U := U) hU (Layout.domain m j) x) (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ
  measured : Certificate (t.fee (Arm.test σ k j) j hj) hν h α
    (table (U := U) hU (Layout.domain m j) x) f₁ g₁ e D n₀ θ A₀ C b₀ a.δ
  row : ∀ i, ∀ hi : i ≤ n, ∃ u : Row (Live.half a) hν h hi center α
      (table (U := U) hU (Layout.domain m j) x) lab U s x k P Z G β σ H A₂ τ (g i),
    u.fine = f₁ i ∧ u.child = g₁ i ∧ Restore.Terminal.Exact h hi center
      (table (U := U) hU (Layout.domain m j) x) lab q₁ q₀ u.child u.parent
  cover : (B:ℝ)^n ≤ R.val*width L
  volume : ∀ i ≤ n, (B:ℝ)^i * (scale F (0+n*F.long) j).val ≤ (width m:ℝ)^j
  floor : ∀ i ≤ n, (j:ℝ)^d ≤ (Layout.level F.ratio (scale F (0+n*F.long) j) i).val
  returns : ∀ y : X, ‖y‖ ≤ 1 → Epoch.Returns (table (U := U) hU (Layout.domain m j) x)
    k (V s j x y) σ (1+a.u.l*H) (Record.accuracy m σ)
  levels : ∀ y : X, ‖y‖ ≤ 1 → MeasuredLevels n j k F
    (field F b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s x y) σ
  control : ∀ y : X, ‖y‖ ≤ 1 →
    let Q := table (U := U) hU (Layout.domain m j) x
    let S := h.system Q f₁ g₁
    let W := signal h Q k σ (V s j x y)
    let Y := field F b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s x y
    let r := scale F (0+n*F.long) j
    Compared S B r.val W n j k F Y ∧
      ∀ z : κ, Estimate S B r.val (S.outside n z) W n k ((B:ℝ)^3*a.a.r) (exp (4*σ*j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
