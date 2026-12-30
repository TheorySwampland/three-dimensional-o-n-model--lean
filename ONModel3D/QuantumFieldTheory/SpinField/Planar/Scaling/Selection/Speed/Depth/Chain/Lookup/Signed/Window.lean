module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Fourth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! A single window controls the radial derivative and the second
moment. Its frequency threshold is independent of the alphabet
and of every quantization parameter. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

open Stress.Fixed.Construction.Mesh.Root.Block (center)

variable {ν : State} {K B D α C Δ : ℝ} {ψ : RealTest}

open Gain (projected radial projected_le slope_continuous smooth)

theorem estimates (r : Rates ν K B D) (g : Growth ν α C)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (e : Tag.Gain) (hΔ : Δ < 3) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ > (0:ℝ), ∀ {I A : Type} [Fintype I] [Fintype A]
    (f : I → RealTest) (R : Tag.Vector I → Law A)
    (_hR : ∀ a x, AnalyticAt ℝ (fun u => (R u).mass a) x)
    (_hs : ∀ freq : ℝ, ∃ K : ℝ, Draw.Stable (Tag.channel e R freq) K),
    ∀ ε > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀,
      ∀ {J : Type} [Fintype J] (u : J → RealTest), ∃ V ≥ (0:ℝ), ∀ᶠ m : ℕ in atTop,
        let z := (width m:ℝ)^Δ
        ∀ {l : ℕ} {P : Sensor (A × Tag.Bits) 0 l},
        Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
        (∫ σ, ‖Mask.vector ψ f u m z P 0 σ‖^2 ∂(freeCube (reference (combine m l))).toMeasure) ≤ V ∧
        ∀ a, let φ := fun x => (Normalize.table J t (Tag.channel e R freq) x).mass a
             let X := Mask.vector ψ f u m z P 0
             projected (combine m l) (fun σ => fderiv ℝ φ (X σ) (X σ)) ≤ ε := by
  obtain ⟨a,ha,h⟩ := window r g Current.bounded_twist h₀ hn e hΔ
  refine ⟨a,ha,fun freq hfreq => ?_⟩
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hw⟩ := h freq hfreq.1 hfreq.2
  refine ⟨δ,hδ,?_⟩
  intro I A _ _ f R hR hs ε hε
  have hh := hlo.trans_le hhi
  have hη := div_pos hε hh
  obtain ⟨L,hL⟩ := hs freq
  obtain ⟨U,_,hU⟩ := Stair.main_bound g.free (Tag.menu ψ f)
  obtain ⟨T,hT,hs'⟩ := Normalize.Radial.small L U hlo (sq_pos_of_pos hη)
  refine ⟨min T 1,lt_min hT one_pos,?_⟩
  intro t ht J _ u
  obtain ⟨_,_,hc⟩ := smooth J ht.1 (ht.2.trans (min_le_right _ _)) hL
    (Tag.channel_analytic e R freq hR)
  obtain ⟨V,hV,hv⟩ := Normalize.Coin.Pair.fourth g.free (Tag.menu ψ f) u Prod.snd
  refine ⟨2 * hi^2 * (1 + (1 + V)),by positivity,?_⟩
  filter_upwards [hw f u t ht.1] with m hm
  intro z l P hrdy hp
  let X := Mask.vector ψ f u m z P 0
  let π := freeCube (reference (combine m l))
  obtain ⟨b,hb,hb'⟩ := hm P hrdy.radius hp.1 hp.2.2 hrdy.ratio
    (window_free_exterior (combine m l))
  have hreg : Stair.Region π 0 (combine m l) 0 := by
    simpa only [π,reference,Stair.Region,center,smul_zero,zero_add] using
      window_free_exterior (combine m l)
  let Z := Stair.total ν 0 (combine m l) (Tag.menu ψ f) u Prod.snd 0
  have hx : Continuous X := Noise.average_continuous hp.1.vector.continuous ..
  have hy : Continuous (fun σ => b⁻¹ • X σ) := hx.const_smul b⁻¹
  have hz : Continuous Z := Stair.continuous_readings ..
  have hslow := Normalize.Radial.slow hL hlo ht.1 (hs' t ht.1 (ht.2.trans (min_le_left _ _)))
    hz hy (hU hreg.inside u Prod.snd) (hrdy.accuracy hreg) hb'
  have ht₁ : (t^2)^2 ≤ 1 :=
    pow_le_one₀ (sq_nonneg t) (pow_le_one₀ ht.1.le (ht.2.trans (min_le_right _ _)))
  refine ⟨mean_square (hlo.trans_le hb.1) hb.2 hx hz (hb'.trans ht₁) (hv hreg.inside),?_⟩
  intro a φ _
  have hd : Noise.Control φ _ := (hc a).1
  have hD := slope_continuous hd
  have hr := radial hslow hlo hb hη.le a hd.diff hD hy
  simp only [smul_smul,mul_inv_cancel₀ (hlo.trans_le hb.1).ne',one_smul,
    div_mul_cancel₀ _ hh.ne'] at hr
  have hm' := hrdy.radius
  exact (projected_le (by unfold combine; omega : 1 ≤ combine m l)
    ((hD.comp hx).clm_apply hx)).trans hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
