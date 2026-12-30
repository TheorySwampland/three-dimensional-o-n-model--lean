module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Deterministic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! The signed contraction uses the same chosen lookup in both the
deterministic and private terms. Its strength is prescribed before
the auxiliary windows, approximation precision and blocking width. -/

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
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : State} {Δ : ℝ} {ψ : RealTest}

theorem contract (hν : IsFreeBoundaryState betaChi ν) (e : Tag.Gain)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hΔ : Δ < 3/4) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ}
      {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε₀ d₀ : ℝ} (_h : Tag.Fits ν ε₀ f R e d₀),
    ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀,
      ∀ {J : Type} [Fintype J] (u : J → RealTest),
      (∀ j x, 3/8 < ‖x‖ → u j x = 0) → ∀ B ≥ (0:ℝ), ∃ L > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits),
      (∃ M ≥ (0:ℝ), ∀ a, Noise.Control (fun x => (U x).mass a) M) →
      (∀ a x, ‖fderiv ℝ (fun y => (U y).mass a) x‖ ≤ B) →
      (∀ x, ‖x‖ ≤ L → ∀ a, ‖fderiv ℝ (fun y => (U y).mass a) x -
        fderiv ℝ (fun y => (Normalize.table J t (Tag.channel e R freq) y).mass a) x‖ ≤ ε) →
      ∀ᶠ m : ℕ in atTop,
        let z := (width m:ℝ)^Δ
        Shrinks ν ψ f e freq δ u m z t η U := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨b,hb,hdet⟩ := deterministic hν e h₀ hn hψ (hΔ.trans (by norm_num))
  refine ⟨b,hb,?_⟩
  intro freq hf A _ _ q r f R ε₀ d₀ h
  obtain ⟨δ,hδ,ht'⟩ := hdet freq hf h
  refine ⟨δ,hδ,fun η hη => ?_⟩
  let k := (Fintype.card (A × Tag.Bits):ℝ)
  have hk : 0 < k+k+1 := by unfold k; positivity
  let θ := η/(k+k+1)
  have hθ : 0 < θ := div_pos hη hk
  obtain ⟨T,hT,hm'⟩ := ht' θ hθ
  refine ⟨T,hT,?_⟩
  intro t ht J _ u hu B hB
  obtain ⟨L,hL,ε,hε,hm⟩ := hm' t ht u hu B hB
  refine ⟨L,hL,ε,hε,?_⟩
  rintro U ⟨M,hM,hcoord⟩ hU he
  obtain ⟨W,hW,hweights⟩ := Gain.weights (Tag.menu ψ f) u
  have hc := (Gain.Private.fee_zero (Fintype.card (Tag.Slot (Piece.Row q r) J)) M W hΔ hW).mul_const H
  rw [zero_mul] at hc
  filter_upwards [hm U ⟨M,hM,hcoord⟩ hU he,hc.eventually_le_const hθ,eventually_ge_atTop (1:ℕ)]
    with m hmain hfee hm₀
  intro z l P V d hr hP hp' hv K L' Y
  have hy := Gain.Private.output_continuous K hp' hv.continuous
  refine (Gain.wall_total (l := L') hy hθ hv.nonneg (fun a => ?_)).trans_eq ?_
  · exact hv.cost hP.1 hp' hH hp hm₀ hW (Mask.coefficient m (Tag.menu ψ f) u)
      Tag.color U (hweights m) a (hcoord a) hfee (hmain hr hP hv.vector hv.nonneg hv.marker_mean a)
  · exact congrArg (· * d) (mul_div_cancel₀ η hk.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
