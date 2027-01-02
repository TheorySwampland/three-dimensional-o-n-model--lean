module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.AtCenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Visit.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Assembly.Certified
import Mathlib.Tactic.NormNum

/-! Evaluate the moving reading on the same measured rows and the same selected set of original legs. -/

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

variable {h : Context K N J B u.n p R ρ F b ε u.entrance}
    (c : Certified a t hν h z₀.sensor e (TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) (hbase s (-(j:ℤ))) (Layout.domain m J) x)
      lab U V s j (Nat.pow_le_pow_left z₀.support 2)
      x C D n₀ θ Z G β H A₂ M z₀.schedule.timely.1)
    {E₁ E₂ σ₁ : ℝ} {g : ℕ}

open Reconcile
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
variable {t₂ : F.Tone} {q₀ : Flow.Sphere} {τ₁ : F.Tables}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₁ : ℕ → ℝ} {R₂ : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
variable {P₃ : ℕ} {T₃ : Finset Signal.Mark}
local notation "M₅" => Density.Graph.Measure.pinned (j := j) K g lab hb₁ (Layout.domain m J) x p T₃
local notation "L₅" => Density.Graph.Limb.reader Q₁ (Density.Graph.Limb.joint b t₂ (Prod.fst q₀) u.entrance (u.n-1) j (Endpoint.measured h c.f₁) M₅)


open Density.Graph
open Network.Flow (Wide)
variable {v₃ : Wide} {p₃ : Family ℕ X (Table.Map F.Tone)}
    {M₆ P₄ : ℕ} {T₄ E₄ : ℝ}

omit [Nonempty A] in
theorem Segment.applied_at (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hD : TreeJet.Layout.budget m N ≤ D) (hσ : σ ∈ Set.Ioc (0:ℝ) 1)
    (hv : Density.Graph.Measure.Visit.ResultWith w₁ b K g lab U hbase ε ρ τ₁ v₃ R₂ p₃ s j k M₆ P₄ P₃ C E₄ H T₄)
    (hh : T₄ ≤ A₂) (hx : ‖x‖ ≤ 1) (hm : 1 ≤ m₂)
    (hq : q₀.2.val = F.period^v₀)
    (ht : F.size t₂ ≤ E₄ * Meet.window w₁ s)
    (hp : ‖p - Collision.cell (Signal.step F j) (q₀.1-Limb.origin t₂)‖ ≤ 1)
    (hT : T₃.card ≤ P₃) :
    Density.Graph.Measure.Applied w₁ b L₅ τ₁ v₃ R₂ p₃ s x k M₆ t₂ ε j q₀.1
      (4*(q₀.2.val/F.ratio.val)) (E₄ * Meet.window w₁ s) P₄ := by
  have hJ : J = C*j := z₀.length
  subst J
  have hδ : Layout.precision a.u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Layout.precision_pos a.u).le,(Layout.precision_le a.u).trans
      (a.u.tuning.narrow.2.trans (by norm_num))⟩
  have hw := hv t₂ ht x hx q₀.1 p hp N hN B u.n (u.n-1) (Nat.sub_le ..)
    R u.entrance h c.f₁ σ hσ _ hδ A₂ hh D hD
    (z₀.evidence hb₁ x hx).outer (c.known hC rfl) T₃ hT
  dsimp only at hw
  rw [u.smaller hq hm] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
