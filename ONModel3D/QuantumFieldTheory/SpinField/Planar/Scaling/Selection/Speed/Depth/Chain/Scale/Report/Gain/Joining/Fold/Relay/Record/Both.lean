module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Present one child on the entire arm and use that very arm at its final exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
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
    {hp : ‖p‖ ≤ width m} {t : Budget a.u k l M σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A] {d : ℕ} {ψ δ₀ : ℝ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g
local notation "T₀" => ticket (a := a) t
local notation "rate₀" => (B:ℝ)^3*a.a.r

theorem both (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hrow : ∀ i, ∀ hi : i ≤ n, Nonempty
      (Row a hν h hi hp α Q lab E s x k 0 Z G β σ H A₂ τ (g i)))
    (hσ : 0 < σ) (hH : 0 ≤ H) (hm : j+n ≤ l*j)
    (ha : Schedule a t m d j G Z β H A₂ ψ δ₀)
    (hz : Z ≤ D₀) (hG : 0 ≤ G) (hβ : 0 < β) (hL : (B:ℝ)^n ≤ R.val*width L)
    (hr : (j:ℝ)^d ≤ r.val) (hu : r.val ≤ B*(j:ℝ)^d)
    (hv : ∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j)
    (hn : (j:ℝ)^d ≤ (Layout.level F.ratio r n).val)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (V : Word A (j^2) → Direction)
    (ht : Epoch.Returns Q k V σ (1+a.u.l*H) (accuracy m σ))
    {high : Prop} (hh : high → Relay.Positive.Scale m j (Layout.level F.ratio r n)) :
    Both (↥(Layout.domain m j) → A)
      (fun q : Fin (n+1) => amount h (Nat.le_of_lt_succ q.isLt) hp Q lab E s x V)
      k j B r.val rate₀ (exp (4*σ*j)) (Clock.price T₀ a.c G Z σ β d j)
      (Near.exponent B (Clock.base a.u M)) (min τ 1) δ₀ high := by
  refine ⟨S₀,signal h Q k σ V,?_,?_⟩
  · intro q z b'
    have hi : q.val ≤ n := Nat.le_of_lt_succ q.isLt
    obtain ⟨u⟩ := hrow q.val hi
    refine ⟨u.output z b',?_⟩
    intro o ho
    exact ⟨u.uniform (t := t) (hj := hj) c hσ hm ha.timely hz hG hβ hL hr
      (ha.bounds r hu) V z b' o ho,
      (u.release (t := t) (hj := hj) c hH hσ hs ha.release (hv _ hi) V ht z b' o ho).trans
        ha.release.small⟩
  intro h₁ z
  obtain ⟨u⟩ := hrow n le_rfl
  have he := u.release (t := t) (hj := hj) c hH hσ hs ha.release (hv n le_rfl) V ht z
  exact ⟨_,_,u.sharp (t := t) (hj := hj) c hσ hm ha hz hG hβ hL hn hu hs (hh h₁) V z,
    he true k le_rfl,he false k le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
