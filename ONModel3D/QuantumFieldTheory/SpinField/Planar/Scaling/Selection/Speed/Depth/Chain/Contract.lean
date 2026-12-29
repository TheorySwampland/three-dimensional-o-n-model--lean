module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Noise.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Range
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A strict contraction for two actual reporting rules on the same
spins. At the next radius the error is tested in the parent's own
free cube. The inequality has no additive term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Thermal.Exclusion.Wall.Prediction (pin)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open UniqueCFT.Report (Law)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

def square {l : ℕ} (P Q : Sensor A 0 l) :=
  ∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure

theorem square_nonneg {l : ℕ} (P Q : Sensor A 0 l) : 0 ≤ square P Q :=
  integral_nonneg fun _ => sq_nonneg _

def Admissible (ν : State) (ψ : RealTest) (e : Tag.Gain) (freq δ : ℝ)
    {l : ℕ} (P : Sensor (A × Tag.Bits) 0 l) : Prop :=
  Tag.Aligned l P.read ∧ Repeated l P.read ∧
    (∫ σ, |Tag.average P 0 σ - e.val * Real.sin (freq *
      Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ

def Contracts (ν : State) (ψ : RealTest) (f : I → RealTest)
    (R : Tag.Vector I → Law A) (e : Tag.Gain) (freq δ : ℝ)
    (g : J → RealTest) (m : ℕ) (z t : ℝ) : Prop :=
  ∀ {l : ℕ} {P Q : Sensor (A × Tag.Bits) 0 l}, Tag.Ready ν (1/2) 2 g m z t l →
    Admissible ν ψ e freq δ P → Admissible ν ψ e freq δ Q →
    let K := Mask.update ψ f R e freq g m z t
    square (one P m K).output (one Q m K).output ≤ square P Q / 4

variable {ν : State} {ψ : RealTest} {Δ : ℝ}

theorem contract (hν : IsFreeBoundaryState betaChi ν) (h₀ : 0 < ψ 0)
    (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3/4)
    (f : I → RealTest) (R : Tag.Vector I → Law A) (e : Tag.Gain)
    (hR : ∀ a x, AnalyticAt ℝ (fun u => (R u).mass a) x)
    (hs : ∀ freq : ℝ, ∃ K : ℝ, Draw.Stable (Tag.channel e R freq) K) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∀ {J : Type} [Fintype J] (g : J → RealTest), ∀ᶠ m : ℕ in atTop,
        Contracts ν ψ f R e freq δ g m ((width m:ℝ)^Δ) t := by
  obtain ⟨K,B,D,α,C,hr,ha⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨u,hu,hs₁⟩ := relative_marker hr ha h₀ hn e
  obtain ⟨v,hv,hs₂⟩ := window hr ha Current.bounded_twist h₀ hn e (hΔ.trans (by norm_num))
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨U,_,hU⟩ := Stair.main_bound hν (Tag.menu ψ f)
  refine ⟨min u v,lt_min hu hv,fun freq hf => ?_⟩
  obtain ⟨δ,a₀,M,hδ,ha₀,hM,hpair⟩ := hs₁ freq ⟨hf.1,hf.2.trans (min_le_left _ _)⟩
  obtain ⟨γ,b₀,b₁,hγ,hb₀,hb₁,hw⟩ := hs₂ freq hf.1 (hf.2.trans (min_le_right _ _))
  obtain ⟨_,hT⟩ := hs freq
  have hlo : 0 < min b₀ (a₀*b₀) := lt_min hb₀ (mul_pos ha₀ hb₀)
  obtain ⟨T,ht₀,hstep⟩ := Normalize.Radial.step hT hlo (b₁^2*M^2) U
  refine ⟨min δ γ,T,lt_min hδ hγ,ht₀,?_⟩
  intro t ht J _ g
  obtain ⟨ξ,hξ,hd⟩ := hstep t ht.1 ht.2 J
  filter_upwards [hw f g t ht.1,masked_square ha hH hp ψ f g hM hξ,
    masked_noise hH hp ψ f e R freq g hΔ hR ht.1 (by norm_num : (0:ℝ) < 1/8)]
    with m hw' hpair' hnoise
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
  have hrad := hd (π := π) (X := X) (Y := fun σ => b⁻¹ • Y σ) (Z := Z)
    hlower ((min_le_left _ _).trans hb.1) he hx ((continuous_const (y := b⁻¹)).smul hy)
    hZ (hU hreg.inside g Prod.snd) (hrdy.accuracy hreg) hb'
  simp only [smul_smul,mul_inv_cancel_right₀ hbpos.ne',mul_inv_cancel₀ hbpos.ne',one_smul] at hrad
  have hc := hrad hsq
  have ht' := hnoise hP.1 hQ.1 hP.2.1 hQ.2.1 hd₂.ge
  refine ht'.trans ((add_le_add (mul_le_mul_of_nonneg_left hc zero_le_two) le_rfl).trans ?_)
  change 2*(d^2/16) + 1/8*d^2 ≤ square P Q/4
  linarith only [hd₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
