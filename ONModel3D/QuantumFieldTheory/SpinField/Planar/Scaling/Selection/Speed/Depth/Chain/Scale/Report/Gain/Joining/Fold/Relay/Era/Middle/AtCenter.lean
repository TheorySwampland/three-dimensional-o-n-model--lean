module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Ready

/-! Select the actual measured rows at a movable center from the common sensor and the same signed segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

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
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k 2 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}


open Trace.Dilate (Ready Certified)
variable {d₁ m₂ : ℕ} {v₀ : ℤ} {x y : X}
    (u : Segment F d₁ j J m₂ v₀)
    (z₀ : Ready (U := U) a t hν e R ρ ψ g₀ ξ τ₀ hc γ q θ η hbase lab V
      (s,j) C J T N D n₀ L₀ Lmin Z G β H A₂ M)
local notation "hb₁" => hbase s (-(j:ℤ))
local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₁ (Layout.domain m J) x

omit [Nonempty A] in
theorem Segment.at_center (hF : F.period = (width m:ℝ))
    (hj : 7 ≤ J) (hd : 4*N+8 ≤ d₁) (hp : ‖p‖ ≤ F.period^J)
    (ha : Trace.Range.Available K N J B R ρ F b ε) (hx : ‖x‖ ≤ 1) :
    ∃ h : Context K N J B u.n p R ρ F b ε u.entrance,
      Nonempty (Certified a t hν h z₀.sensor e Q₁ lab U V s j (Nat.pow_le_pow_left z₀.support 2)
        x C D n₀ θ Z G β H A₂ M z₀.schedule.timely.1) := by
  have h := u.context hF hj hd hp ha
  obtain ⟨hr,hv⟩ := u.start h hF (by omega) hd
  exact ⟨h,z₀.read hb₁ x hx h hr hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
