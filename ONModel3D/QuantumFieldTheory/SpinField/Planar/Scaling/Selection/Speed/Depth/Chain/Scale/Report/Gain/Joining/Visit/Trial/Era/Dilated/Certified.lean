module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial

/-! Certify the true row at each stop of an arm with arbitrary center. The enlarged box and the original layer carry distinct depth indices. -/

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

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N J B n p R ρ F b ε r} {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {Q : TreeJet.Model (↥(Layout.domain m J) → A)}
    {lab : Fin 2 → A → ℝ} {x : X} {hl : j^2 ≤ J^2} {hj : 1 ≤ J}

structure Certified (a : Fund ν b D₀ A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ)
    (hν : IsFreeBoundaryState betaChi ν) (h : Context K N J B n p R ρ F b ε r)
    (α : Sensor A 0 L) (e : OrthonormalBasis κ ℝ (low Λ b.base w))
    (Q : TreeJet.Model (↥(Layout.domain m J) → A)) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction) (s j : ℕ) (hl : j^2 ≤ J^2)
    (x : X) (C D n₀ : ℕ) (θ Z G β H A₂ M : ℝ) (hj : 1 ≤ J) where
  g : ℕ → Readout A ℝ m N J ρ
  f₁ : ℕ → Readout A Direction m N J ρ
  g₁ : ℕ → Readout A ℝ m N J ρ
  constant : Certificate (t.fee (Arm.test σ k J) J hj) hν h α Q
    (fun i => Compare.lift (g i)) g e D n₀ θ A₀ C₀ b₀ a.δ
  measured : Certificate (t.fee (Arm.test σ k J) J hj) hν h α Q f₁ g₁ e D n₀ θ A₀ C₀ b₀ a.δ
  row : ∀ i, ∀ hi : i ≤ n, ∃ u : Marker.Row (Live.half a) hν h hi α Q
      lab (U ∘ layer C) s x k Z G β σ H A₂ (g i),
    u.fine = f₁ i ∧ u.child = g₁ i
  cover : (B:ℝ)^n ≤ R.val*width L
  volume : ∀ i ≤ n, (B:ℝ)^i * r.val ≤ (width m:ℝ)^J
  floor : ∀ i ≤ n, (J:ℝ)^(4*N+8) ≤ (Layout.level F.ratio r i).val
  price : ∀ y : X, ‖y‖ ≤ 1 →
    let X₀ := Record.signal h Q k σ (Potential.Posterior.crop hl (V s j x y))
    ∀ i, ∀ hi : i ≤ n, ∀ z o, o ≤ k →
      |coeff o (Lag.observed (Record.system h Q g) B r.val
        ((h.outside hi (f₁ i) (g₁ i) z).value) X₀ i) -
        Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
          (Layout.level F.ratio r i) z x y o| ≤ exp (-M*J)

omit [Nonempty A] in
theorem Certified.bound
    (c : Certified a t hν h α e Q lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)
    (ht : Schedule a t m N J G Z β H A₂ M) (y : X) (hy : ‖y‖ ≤ 1)
    (hb : ∀ i ≤ n, ∀ z o, o ≤ k →
      |Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
        (Layout.level F.ratio r i) z x y o| ≤ exp (σ*J)) :
    ∀ i, ∀ hi : i ≤ n, ∀ z o, o ≤ k →
      |coeff o (Lag.observed (Record.system h Q c.g) B r.val
        ((h.outside hi (c.f₁ i) (c.g₁ i) z).value)
        (Record.signal h Q k σ (Potential.Posterior.crop hl (V s j x y))) i)| ≤ exp (4*σ*J) := by
  intro i hi z o ho
  exact Era.restored (c.price y hy i hi z o ho) (hb i hi z o ho) ht.absorb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
