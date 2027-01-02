module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Claim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Finish.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Finish.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial predictions, scalar arm and true two-point reference are selected on one common sensor. An arbitrary prescribed error is reached after fixing all gross bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Finish

open Critical Filter Reference TreeJet WordJet NonGaussian
open Real (exp)
open Relay.Layout (Placed domain)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Survey (Index)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m g : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {T T' : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

set_option maxHeartbeats 3400000
set_option maxRecDepth 6000

variable {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 1024 in
theorem assembled (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hh : ∀ᶠ s in l, T' s ≤ T s)
    (hV : ∀ k : ℕ, ∀ᶠ a in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Axial.Fixed β k (V a.1 a.2 x y))
    (hscalar : Relay.Trace.Claim hν ψ e ξ τ hc β q l T' U V)
    (hi : ∃ N₀ ≥ 2, ∀ N ≥ N₀, ∀ c ≥ (1:ℕ), ∀ P ≥ 4*N+10,
      ∀ B ≥ TreeJet.Layout.budget m N, ∀ k : ℕ, ∀ θ > (0:ℝ), ∀ ε > (0:ℝ),
      ∀ τ ∈ Set.Ioc (0:ℝ) (ε/4), ∀ M ≥ (1:ℝ), ∀ H ≥ (1:ℝ),
      ∀ {ρ : ℝ} (w : Expense.Price ν m ρ), 4*ρ*c ≤ ε/2 →
        Initial.Prepared hν w hc β mark N c P B k θ τ ε M H) :
    Merge.Predicted l T' K g mark U V h.baseline := by
  obtain ⟨N₀,_,L₀,_,hs⟩ := Density.Pairing.Ring.supply hν h.production h.internal h.respects hc
  obtain ⟨L₁,_,M₁,hM₁,hp⟩ := prices hν hf hζ hg hm hc h hmark hh
  obtain ⟨N₁,hN₁,hi⟩ := hi
  intro k
  obtain ⟨σ,hσ,M,W,hM,hw⟩ := select hg hm k
  obtain ⟨N₂,_,hsc⟩ := hscalar k
  let N' := max N₀ (max N₁ N₂)
  refine ⟨σ,hσ,N',hN₁.trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro N hN c hc' P hP θ hθ ε hε C hC δ _ L
  have h₀ : N₀ ≤ N := (le_max_left ..).trans hN
  have h₁ : N₁ ≤ N := (le_max_left ..).trans ((le_max_right ..).trans hN)
  have h₂ : N₂ ≤ N := (le_max_right ..).trans ((le_max_right ..).trans hN)
  let μ := ε/8
  have hμ : 0 < μ := by unfold μ; positivity
  have hm' : 0 < μ/4 := by positivity
  obtain ⟨ρ,hρ,hcost⟩ := rate hμ c
  obtain ⟨w,hq,hU,D,hD,hlim⟩ := hw ρ hρ
  obtain ⟨τ₀,hτ₀,hsc⟩ := hsc N h₂ c hc' _ hm'
  refine ⟨min τ₀ (μ/4),lt_min hτ₀ hm',?_⟩
  intro τ' hτ'
  obtain ⟨hτ₁,hτ₂⟩ := le_min_iff.mp hτ'.2
  obtain ⟨H₀,hH₀,hsensor⟩ := hsc τ' ⟨hτ'.1,hτ₁⟩
  let B := TreeJet.Layout.budget m N
  obtain ⟨L₂,_,G,hG,hstart⟩ := hi N h₁ c hc' P hP B le_rfl k θ hθ μ hμ τ'
    ⟨hτ'.1,hτ₂⟩ M₁ hM₁ H₀ hH₀ w hcost
  let G' := Weight.bound c L G
  have hG' : 1 ≤ G' := Weight.bound_one c L (zero_le_one.trans hG)
  refine ⟨G',hG',D,hD,?_⟩
  intro A₀ hA
  let E := Weight.target G' A₀
  have hE : 0 < E := Weight.target_pos hG' hA
  have hh' := shorter hh
  have hC' : 0 < 2*C := by linarith only [hC]
  have hbudget := Weight.result w hσ hμ hcost hC' (zero_le_one.trans hG) hA
    hM.1 hq hD hlim P L
  have hx := (hs N h₀ B le_rfl c hc' w hU hM k θ hθ E).filter_mono hh'
  filter_upwards [hsensor (E+θ) (add_nonneg hE.le hθ.le) (max L₀ (max L₁ L₂)),
    hx,hp k θ hθ,(hV k).filter_mono hh',late_high.eventually (hstart E hE.le),
    late_high.eventually hbudget] with a ha hs hp hsym hinit hbud
  obtain ⟨L',hL',π,hπ,hpass,hread⟩ := ha
  have hL₀ : L₀ ≤ L' := (le_max_left ..).trans hL'
  have hL₁ : L₁ ≤ L' := (le_max_left ..).trans ((le_max_right ..).trans hL')
  have hL₂ : L₂ ≤ L' := (le_max_right ..).trans ((le_max_right ..).trans hL')
  intro j x y hxx hy p hr i v hv z d n R _ hlen hR hupper hl u r hz ht
  have hRd : R ≤ d := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _)
    (le_trans (by norm_num) hC))
  have hn : n ≤ d := by
    have hnd : n ≤ R := Nat.cast_le (α := ℝ) |>.mp
      ((le_mul_of_one_le_left (Nat.cast_nonneg n) (le_trans (by norm_num) hD)).trans hlen)
    exact hnd.trans hRd
  have h₃ := hread (h.baseline _ _) x hxx
  have hs' := hs (h.baseline _ _) x hxx L' hL₀ π hπ.covariant hπ.repeated hpass h₃.1
  have hprice := hp L' hL₁ π hπ x hxx hr i
  have h₄ := hinit L' hL₂ π hπ.covariant hπ.repeated hpass _ h₃.1 hs'.stage hs'.stable
    hprice (hsym x hxx y hy) z v (hr.upper i) hn hz ht u
    (fun D hD₁ hD₂ hD₃ => h₃.2 y hy (z+v) D hD₁ hD₂ hD₃ ht)
  have hout := output hc (h.baseline a.1 (-(a.2:ℤ))) (V a.1 a.2)
    («mark» := mark) (x := x) (y := y) (τ := τ')
    hbud hs' (p.get i).2.2 hv hR hRd hupper hl hlen hz ht u r h₄
  rw [show 8*μ = ε by unfold μ; ring] at hout
  exact hout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Finish
end
