module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Source.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Run one fixed physical sample to the last measurement without choosing another chart or changing the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Run

open Critical Filter NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay.Clock (Fund Budget)
open Relay.Epoch.Physical (Sample)
open Relay.Layout (Context)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {g : Tag.Gain} {ξ τ₀ ζ α C₁ A₀ C b₀ w : ℝ}
    {m B L L₀ n₀ n j i k N D t₀ : ℕ} {l : Filter ℕ} {T : ℕ → ℕ} {Λ : FieldLaw 2}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {hν : IsFreeBoundaryState betaChi ν} {b : Book κ}
    [FiniteDimensional ℝ (low Λ b.base w)]
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)} {R ρ r : Spacing}

variable {hc : Meet.Mixing.Interior K} {hbase : ∀ s t, Baseline U s t}
    {z : ℕ × ℕ} {P : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {p : Site} {F : Flow.Frame κ} {d : ℕ} {lab : Fin 2 → A × Tag.Bits → ℝ}
    {D₀ Z G ε β σ H A₂ τ θ η ψ₀ δ₀ : ℝ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k 2 2 σ} {x : X}
    {high : Prop}

local notation "Q₀" => table (U := U) (hbase (Prod.fst z) (-((Prod.snd z : ℕ):ℤ))) (Layout.domain m (Prod.snd z)) x

theorem dispatch (hp : Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ₀ hc γ q
      θ η hbase z P W)
    (ht : Schedule a t m d z.2 G Z β H A₂ ψ₀ δ₀)
    (hres : Relative.Resolution ν z.2 N n₀ θ) (hD : TreeJet.Layout.budget m N ≤ D)
    (h : Context K N z.2 B n p R ρ F b ε r) (hu : ‖p‖ ≤ width m)
    (hC : 0 ≤ C) (hZ : 1 ≤ Z) (hz : Z ≤ D₀) (hG : 0 ≤ G) (hβ : 0 < β) (hB : 1 < B)
    (hσ : 0 < σ) (hH : 0 ≤ H)
    (he : Epoch.Evidence K a.u D z.2 k σ t.c A₂ Q₀)
    (hm : Available a hν h hu P Q₀ lab U z.1 x k 0 Z G β σ H A₂ τ)
    (hr : (z.2:ℝ)^d ≤ r.val) (hr' : r.val ≤ B*(z.2:ℝ)^d)
    (hn : (B:ℝ)^n*r.val ≤ (width m:ℝ)^z.2)
    (hstop : n ≤ z.2) (hi : high → Relay.Positive.Scale m z.2 (Layout.level F.ratio r n))
    (V : Word (A × Tag.Bits) (z.2^2) → Direction)
    (hX : Epoch.Returns Q₀ k V σ (1+a.u.l*H) (accuracy m σ)) :
    Both (↥(Layout.domain m z.2) → A × Tag.Bits)
      (fun j : Fin (n+1) => amount h (Nat.le_of_lt_succ j.isLt) hu Q₀ lab U z.1 x V)
      k z.2 B r.val ((B:ℝ)^3*a.a.r) (exp (4*σ*z.2))
      (Clock.price (ticket (a := a) t) a.c G Z σ β d z.2)
      (Near.exponent B (Clock.base a.u 2)) (min τ 1) δ₀ high := by
  obtain ⟨g',hcert,hrow,hL,hvol,hlo⟩ :=
    hp.route (a := a) (t := t) h hu x hC hZ hz ht.timely hres hD he hm hB hr hn
  exact both (t := t) (hj := ht.timely.1) hcert hrow hσ hH (by omega) ht hz hG hβ
    hL hr hr' hvol (hlo n le_rfl) he.outer V hX hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Run
end
