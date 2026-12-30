module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Result
import Mathlib.Tactic.Linarith

/-! Uniform contraction for two masked reports using one fixed terminal
table. The required contraction can be chosen before the table, and the
approximation is fixed before the lattice block width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Thermal.Exclusion.Wall.Prediction (pin)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open UniqueCFT.Report (Law)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

def Contracts (ν : State) (ψ : RealTest) (f : I → RealTest)
    (e : Tag.Gain) (freq δ : ℝ) (g : J → RealTest) (m : ℕ) (z t η : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) : Prop :=
  ∀ {l : ℕ} {P Q : Sensor (A × Tag.Bits) 0 l}, Tag.Ready ν (1/2) 2 g m z t l →
    Admissible ν ψ e freq δ P → Admissible ν ψ e freq δ Q →
    let K := update ψ f g m z D
    square (one P m K).output (one Q m K).output ≤ η * square P Q

variable {ν : State} {ψ : RealTest} {Δ : ℝ}

theorem contract (hν : IsFreeBoundaryState betaChi ν) (h₀ : 0 < ψ 0)
    (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3/4)
    (e : Tag.Gain) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∀ {I A : Type} [Fintype I] [Fintype A] (f : I → RealTest) (R : Tag.Vector I → Law A)
      (_hR : ∀ a x, AnalyticAt ℝ (fun u => (R u).mass a) x)
      (_hs : ∀ freq : ℝ, ∃ K : ℝ, Draw.Stable (Tag.channel e R freq) K),
    ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ T > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∀ {J : Type} [Fintype J] (g : J → RealTest),
      let F := Normalize.table J t (Tag.channel e R freq)
      ∃ L ≥ (0:ℝ), (∀ a, Noise.Control (fun x => (F x).mass a) L ∧
        ∀ x, ‖fderiv ℝ (fun y => (F y).mass a) x‖ ≤ L) ∧
      ∃ H > (0:ℝ), ∃ ε > (0:ℝ), ∀ {D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)} {B : ℝ},
        (∀ a, Noise.Control (fun x => (D x).mass a) B) →
        (∀ a x, ‖fderiv ℝ (fun y => (D y).mass a) x‖ ≤ Fintype.card (Tag.Slot I J)*L) →
        (∀ x, ‖x‖ ≤ H → ∀ a, ‖fderiv ℝ (fun y => (D y).mass a) x -
          fderiv ℝ (fun y => (F y).mass a) x‖ ≤ ε) →
        ∀ᶠ m : ℕ in atTop, Contracts ν ψ f e freq δ g m ((width m:ℝ)^Δ) t η D := by
  obtain ⟨K,B,D,α,C,hr,ha⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨u,hu,hs₁⟩ := relative_marker hr ha h₀ hn e
  obtain ⟨v,hv,hs₂⟩ := window hr ha Current.bounded_twist h₀ hn e (hΔ.trans (by norm_num))
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro freq hf I A _ _ f R hR hs
  obtain ⟨U,_,hU⟩ := Stair.main_bound hν (Tag.menu ψ f)
  obtain ⟨δ,a₀,M,hδ,ha₀,hM,hpair⟩ := hs₁ freq ⟨hf.1,hf.2.trans (min_le_left _ _)⟩
  obtain ⟨γ,b₀,b₁,hγ,hb₀,hb₁,hw⟩ := hs₂ freq hf.1 (hf.2.trans (min_le_right _ _))
  obtain ⟨_,hT⟩ := hs freq
  have hlo : 0 < min b₀ (a₀*b₀) := lt_min hb₀ (mul_pos ha₀ hb₀)
  refine ⟨min δ γ,lt_min hδ hγ,fun η hη => ?_⟩
  obtain ⟨T,ht₀,hstep⟩ :=
    Normalize.Coin.Pair.step hT hlo (b₁^2*M^2) U b₁ (by positivity : 0 < η/4)
  refine ⟨min T 1,lt_min ht₀ one_pos,?_⟩
  intro t ht J _ g F
  obtain ⟨V,hV,hfour⟩ := Normalize.Coin.Pair.fourth hν (Tag.menu ψ f) g Prod.snd
  obtain ⟨L,hL,hF⟩ := Gain.smooth J ht.1 (ht.2.trans (min_le_right _ _)) hT
    (Tag.channel_analytic e R freq hR)
  obtain ⟨R',ε,τ,hR',hε,hτ,_,hpairstep⟩ :=
    hstep t ht.1 (ht.2.trans (min_le_left _ _)) J hL hV hF
  refine ⟨L,hL,hF,R',hR',ε,hε,?_⟩
  intro D' B' hd hbd hclose
  obtain ⟨ξ,hξ,hdet⟩ := hpairstep hd hbd hclose
  let r := min τ 1
  have hr₀ : 0 < r := lt_min hτ one_pos
  have hr₁ : (r^2)^2 ≤ τ := by
    have hle : r ≤ 1 := min_le_right _ _
    have hle' := pow_le_of_le_one hr₀.le hle (by decide : (2:ℕ) ≠ 0)
    exact (pow_le_of_le_one (sq_nonneg _) (hle'.trans hle) (by decide : (2:ℕ) ≠ 0)).trans
      (hle'.trans (min_le_left _ _))
  filter_upwards [hw f g r hr₀,masked_square ha hH hp ψ f g hM hξ,
    noise_bound hH hp ψ f g hΔ hd (half_pos hη)] with m hw' hpair' hnoise
  intro l P Q hrdy hP hQ
  let z := (width m:ℝ)^Δ
  let π := freeCube (reference (combine m l))
  let d := Real.sqrt (square P Q)
  have hd₂ : d^2 = square P Q := Real.sq_sqrt (square_nonneg _ _)
  obtain ⟨ρ,hρ,hρ',hres⟩ := hpair hrdy.radius hP.1 hQ.1
    (hP.2.2.trans (min_le_left _ _)) (hQ.2.2.trans (min_le_left _ _))
    d (Real.sqrt_nonneg _) hd₂.ge
  obtain ⟨b,hb,hb'⟩ := hw' Q hrdy.radius hQ.1 (hQ.2.2.trans (min_le_right _ _))
    hrdy.ratio (window_free_exterior (combine m l))
  have hreg : Stair.Region π 0 (combine m l) 0 := by
    simpa only [π,reference,Stair.Region,center,smul_zero,zero_add] using window_free_exterior (combine m l)
  have hratio : |Stair.multiplier ν m l z| ≤ 2 :=
    (abs_of_pos ((by norm_num : (0:ℝ) < 1/2).trans_le hrdy.ratio.1)).trans_le hrdy.ratio.2
  have hsq := hpair' hrdy.radius hratio hP.1 hQ.1 hres
  have hbpos := hb₀.trans_le hb.1
  have he : (ρ*b-b)^2 ≤ b₁^2*M^2*d^2 := by
    rw [← sub_one_mul,mul_pow,mul_comm ((ρ-1)^2),mul_assoc (b₁^2),← mul_pow M d]
    exact mul_le_mul (pow_le_pow_left₀ hbpos.le hb.2 2)
      (sq_le_sq.mpr (hρ'.trans (le_abs_self _))) (sq_nonneg _) (sq_nonneg _)
  let X := Mask.vector ψ f g m z P 0
  let Y := Mask.vector ψ f g m z Q 0
  let Z := Stair.total ν 0 (combine m l) (Tag.menu ψ f) g Prod.snd 0
  have hx : Continuous X := Noise.average_continuous hP.1.vector.continuous ..
  have hy : Continuous Y := Noise.average_continuous hQ.1.vector.continuous ..
  have hZ : Continuous Z := Stair.continuous_readings ..
  have hlower := (min_le_right b₀ _).trans (mul_le_mul hρ hb.1 hb₀.le (ha₀.trans_le hρ).le)
  have hrad := hdet (π := π) (X := X) (Y := fun σ => b⁻¹ • Y σ) (Z := Z)
    hlower ((min_le_left _ _).trans hb.1) hb.2 he hx ((continuous_const (y := b⁻¹)).smul hy)
    hZ (hU hreg.inside g Prod.snd) (hfour hreg.inside) (hrdy.accuracy hreg) (hb'.trans hr₁)
  simp only [smul_smul,mul_inv_cancel_right₀ hbpos.ne',mul_inv_cancel₀ hbpos.ne',one_smul] at hrad
  have hc := hrad hsq
  have ht' := hnoise hP.1 hQ.1 hP.2.1 hQ.2.1 hd₂.ge
  refine ht'.trans ((add_le_add (mul_le_mul_of_nonneg_left hc zero_le_two) le_rfl).trans ?_)
  rw [hd₂]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
