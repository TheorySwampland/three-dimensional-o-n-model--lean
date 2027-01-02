module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Half
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Obtain pointwise bounds for all fixed templates on the true clock before the shell index and the signed base shift are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Meet.Mixing (mean)
open Density.Outward (Place Forecast)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m c : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z


open Relay.Layout (Placed domain)
open Meet (depth window)
variable {P w : ℕ → ℝ} {G ε M : ℝ}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A × Tag.Bits) → Direction}

def Bounded {Y : Type} [Fintype Y] (m C j N n₀ q k : ℕ)
    (f : Fin 2 → Y → ℝ) (U : ℤ → Reference.Expansion ℕ Y X)
    (V : X → X → (↥(box (j^2)) → Y) → Direction) (s : ℕ) (G ε M : ℝ) : Prop :=
  ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ l ≥ n₀, 1 ≤ l → Placed m N (C*(2*j)) l 0 →
    ∀ {I : Type} [Fintype I] (p : I → Site) (col : I → Fin 2) (d : ℕ),
      Fintype.card I ≤ q → Locations m C (2*j) d l p →
      ∀ c : Site, (width m:ℝ)^(j/2) ≤ ‖c‖ → 16*(l:ℝ) ≤ ‖c‖ → ‖c‖ ≤ exp (G*j) →
        testNorm k 1 (value f U s j V x y d p col c) ≤
          exp (ε*j)*(‖c‖^3)⁻¹*((l:ℝ)/‖c‖)^Gap.exponent k + exp (-M*j)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6144 in
theorem bounded (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hs : Exchange.Sensors ν ψ e ξ τ hc β q l T)
    (hw : Meet.PositiveScale l w) (hr : Meet.Weight.Room l w P T)
    (hhom : ∀ s n, Homogeneous (q s n))
    (hv : ∀ k r : ℕ, 2 ≤ r → ∀ ε > (0:ℝ), ∀ᶠ z in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r)
        (exp (ε*z.2)) (V z.1 z.2 x y))
    (hsc : Projection.Half hν hc l w U V) (k r : ℕ)
    (hG : 0 ≤ G) (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ N ≥ 3, ∃ n₀ : ℕ, ∃ C ≥ 1, ∀ D ≥ 1, ∀ᶠ s in l,
      let j := depth w D s
      Bounded m C j N n₀ r k mark U (V s j) s G ε M := by
  obtain ⟨H₀,hH,hu⟩ := supply hν hf hζ hg hm hc h hmark hs
  have hh : 0 ≤ H₀ := (by norm_num : (0:ℝ) ≤ 3).trans hH
  have hp : 0 ≤ price H₀ r := mul_nonneg hh (Nat.cast_nonneg _)
  have he := fraction_mem hε r
  obtain ⟨N,hN,n₀,h₀⟩ := Projection.scope (fun j => j/2) hν hm hw hr h.production hsc k
    hG he (show 0 ≤ M+1 by positivity) hp
  have ht : Tendsto (fun c : ℕ => c*2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) tendsto_id
  obtain ⟨C,⟨_,σ,hσ,Z,hZ,hA⟩,hC⟩ :=
    ((ht.eventually h₀).and (eventually_ge_atTop 1)).exists
  have hz : 0 ≤ ask H₀ r Z := add_nonneg (add_nonneg hZ hp) (Nat.cast_nonneg _)
  obtain ⟨r₁,hr₁,hret⟩ := Response.visit h hhom k (C*2) hσ (price H₀ r+1) (M+1)
  refine ⟨N,hN,n₀,C,hC,?_⟩
  intro D hD
  have htime := Fee.visiting hw hr hD
  have hj := Whitney.Read.depth_top hw hD
  filter_upwards [htime.eventually hret,htime.eventually (hv k r₁ hr₁ (σ/2) (half_pos hσ)),
    htime.eventually (hu C hC k (fraction ε r) he (ask H₀ r Z) hz),hA D hD,
    hj.eventually_ge_atTop 1,hj.eventually_ge_atTop r]
    with s h₁ h₂ h₃ h₄ hj₁ hj₂ j x y hx hy l hl hl' u I _ p col d hq a c hc₁ hc₂ hc₃
  have hn : r ≤ C*(2*j) := hj₂.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_left _ hC))
  have hscope : Projection.Scope (j := j) K U (V s j) s (C*(2*j)) N n₀ k (j/2)
      G (fraction ε r) σ (price H₀ r) Z (M+1) := by
    rw [← Nat.mul_assoc]
    exact h₄
  refine estimate (h.baseline s (-(j:ℤ))) (h.consistent _ _) col x y hx hy hq hn hj₁
    hN hh hε hscope a (fun i => h₃ x hx d (p i) (a.positioned i)) ?_ u hl hl' hc₁ hc₂ hc₃
  rw [← Nat.mul_assoc]
  exact h₁ x hx _ (h₂ x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
