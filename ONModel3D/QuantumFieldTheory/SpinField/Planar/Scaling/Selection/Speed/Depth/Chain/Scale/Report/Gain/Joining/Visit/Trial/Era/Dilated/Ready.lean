module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Return

/-! Keep the full-domain sensor, the original baseline and the cost of the insertion even when the requested ring lies below the first stop. -/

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

structure Ready (a : Fund ν b D₀ A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ)
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Λ b.base w)) (R ρ : Spacing)
    (ψ : RealTest) (g₀ : Tag.Gain) (ξ τ₀ : ℝ) (hc : Meet.Mixing.Interior K)
    (γ : Group3 →* Equiv.Perm (A × Tag.Bits)) (q : ℕ → ℤ → Letters (A × Tag.Bits))
    (θ η : ℝ) (hbase : ∀ i t, Baseline U i t) (lab : Fin 2 → A × Tag.Bits → ℝ)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction)
    (z : ℕ × ℕ) (C J T N D n₀ L₀ Lmin : ℕ) (Z G β H A₂ M : ℝ) where
  length : J = C*z.2
  limit : J ≤ T
  support : z.2 ≤ J
  L : ℕ
  large : Lmin ≤ L
  sensor : Sensor (A × Tag.Bits) 0 L
  next : Sensor (A × Tag.Bits) 0 (combine m L)
  sample : Lag.Endcap.Domain.Sample (U := U) hν b e R B A₀ C₀ b₀ n₀ L₀ ψ g₀ ξ τ₀ hc γ q θ η
    hbase z T sensor next
  first : Restore.Passive hc sensor J θ
  second : Restore.Passive hc sensor J η
  resolution : Relative.Resolution ν J N n₀ θ
  schedule : Schedule a t m N J G Z β H A₂ M
  measured : ∀ hb : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X,
    Measured sensor ν (table hb (Layout.domain m J) x)
  evidence : ∀ hb : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    Epoch.Evidence K a.u D J k σ t.c A₂ (table hb (Layout.domain m J) x)
  returns : ∀ hb : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
    Epoch.Returns (table hb (Layout.domain m J) x) k
      (Potential.Posterior.crop (Nat.pow_le_pow_left support 2) (V z.1 z.2 x y)) σ
      (1+a.u.l*H) (Column.accuracy m σ (M+1))
  read : ∀ hb : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ {n : ℕ} {p : Site} {r : Spacing} {F : Flow.Frame κ} {ε : ℝ}
      (h : Context K N J B n p R ρ F b ε r),
    (J:ℝ)^(4*N+8) ≤ r.val → (B:ℝ)^n*r.val ≤ (width m:ℝ)^J →
    Nonempty (Certified a t hν h sensor e (table hb (Layout.domain m J) x)
      lab U V z.1 z.2 (Nat.pow_le_pow_left support 2) x C D n₀ θ Z G β H A₂ M schedule.timely.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
