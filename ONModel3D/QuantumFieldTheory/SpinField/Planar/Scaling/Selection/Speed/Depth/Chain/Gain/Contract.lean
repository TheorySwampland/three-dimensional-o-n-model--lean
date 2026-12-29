module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Deterministic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The Gibbs projection of the exact product derivative is a
strict first-moment contraction. Its factor can be prescribed
before choosing the auxiliary tests and the blocking width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]

def Shrinks (ν : State) (ψ : RealTest) (f : I → RealTest)
    (R : Tag.Vector I → Law B) (e : Tag.Gain) (freq δ : ℝ) (u : J → RealTest)
    (m : ℕ) (z t η : ℝ) : Prop :=
  ∀ {l : ℕ} {P : Sensor (B × Tag.Bits) 0 l} {V : Ω → B × Tag.Bits → ℝ} {d : ℝ},
    Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
    (∀ i a, Continuous fun σ => (P.read σ i).mass a) → Velocity l V d →
    let K := Mask.update ψ f R e freq u m z t
    let L := combine m l
    let U := Private.wall L (Private.output m K P V)
    (∫ σ, ∑ a, |U σ a| ∂(freeCube (reference L)).toMeasure) ≤ η*d

variable {ν : State} {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {Δ ε₀ d₀ : ℝ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}

theorem contract (hν : IsFreeBoundaryState betaChi ν) (h : Tag.Fits ν ε₀ f R e d₀)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hΔ : Δ < 3/4) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀,
      ∀ {J : Type} [Fintype J] (u : J → RealTest),
        (∀ j x, 3/8 < ‖x‖ → u j x = 0) → ∀ᶠ m : ℕ in atTop,
        Shrinks ν ψ f R e freq δ u m ((width m:ℝ)^Δ) t η := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨b,hb,hdet⟩ := deterministic hν h h₀ hn hψ (hΔ.trans (by norm_num))
  refine ⟨b,hb,fun freq hf => ?_⟩
  obtain ⟨δ,hδ,ht'⟩ := hdet freq hf
  obtain ⟨_,hstable⟩ := h.channel_stable freq
  refine ⟨δ,hδ,fun η hη => ?_⟩
  let k := (Fintype.card (A × Tag.Bits):ℝ)
  have hk : 0 < k+k+1 := by unfold k; positivity
  let ε := η/(k+k+1)
  have hε : 0 < ε := div_pos hη hk
  obtain ⟨T,hT,hm'⟩ := ht' ε hε
  refine ⟨min T 1,lt_min hT one_pos,?_⟩
  intro t ht J _ u hu
  obtain ⟨L,_,hcoord⟩ := smooth J ht.1 (ht.2.trans (min_le_right _ _)) hstable
    (Tag.channel_analytic e R freq h.analytic)
  obtain ⟨W,hW,hweights⟩ := weights (Tag.menu ψ f) u
  have hc := (Private.fee_zero (Fintype.card (Tag.Slot (Piece.Row q r) J)) L W hΔ hW).mul_const H
  rw [zero_mul] at hc
  filter_upwards [hm' t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ u hu,
    hc.eventually_le_const hε,eventually_ge_atTop (1:ℕ)] with m hmain hfee hm
  intro l P V d hr hP hp' hv K L' U
  have hU := Private.output_continuous K hp' hv.continuous
  refine (wall_total (l := L') hU hε hv.nonneg (fun a => ?_)).trans_eq ?_
  · exact hv.cost hP.1 hp' hH hp hm hW (Mask.coefficient m (Tag.menu ψ f) u)
      Tag.color (Normalize.table J t (Tag.channel e R freq)) (hweights m) a (hcoord a).1
      hfee (hmain hr hP hv.vector hv.nonneg hv.marker_mean a)
  · exact congrArg (· * d) (mul_div_cancel₀ η hk.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
