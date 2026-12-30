module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Window
import Mathlib.Tactic.Positivity

/-! The signed radial variation remains small for a new terminal
table. Its derivatives need approximate the normalized ones only
on one compact box fixed before taking the coarse width. -/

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

variable {ν : State} {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {Δ ε₀ d₀ : ℝ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}

theorem radial (hν : IsFreeBoundaryState betaChi ν) (h : Tag.Fits ν ε₀ f R e d₀)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀,
      ∀ {J : Type} [Fintype J] (u : J → RealTest),
      ∀ B ≥ (0:ℝ), ∃ L > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits),
      (∃ M ≥ (0:ℝ), ∀ a, Noise.Control (fun x => (U x).mass a) M) →
      (∀ a x, ‖fderiv ℝ (fun y => (U y).mass a) x‖ ≤ B) →
      (∀ x, ‖x‖ ≤ L → ∀ a, ‖fderiv ℝ (fun y => (U y).mass a) x -
        fderiv ℝ (fun y => (Normalize.table J t (Tag.channel e R freq) y).mass a) x‖ ≤ ε) →
      ∀ᶠ m : ℕ in atTop,
        let z := (width m:ℝ)^Δ
        ∀ {l : ℕ} {P : Sensor (A × Tag.Bits) 0 l},
          Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
          ∀ a, let φ := fun x => (U x).mass a
               let X := Mask.vector ψ f u m z P 0
               Gain.projected (combine m l) (fun σ => fderiv ℝ φ (X σ) (X σ)) ≤ η := by
  obtain ⟨K,B,E,α,C,rates,g⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨b,hb,hb'⟩ := mask_second rates g h₀ hn e hΔ f
  obtain ⟨a,ha,ha'⟩ := Gain.primary rates g h₀ hn e hΔ f R h.analytic h.channel_stable
  refine ⟨min a b,lt_min ha hb,fun freq hf => ?_⟩
  obtain ⟨δ,hδ,hp⟩ := ha' freq ⟨hf.1,hf.2.trans (min_le_left _ _)⟩
  obtain ⟨β,hβ,hm⟩ := hb' freq ⟨hf.1,hf.2.trans (min_le_right _ _)⟩
  refine ⟨min δ β,lt_min hδ hβ,fun η hη => ?_⟩
  obtain ⟨T,hT,hsmall⟩ := hp _ (half_pos hη)
  obtain ⟨_,hstable⟩ := h.channel_stable freq
  refine ⟨min T 1,lt_min hT one_pos,?_⟩
  intro t ht J _ u H hH
  obtain ⟨F,hF,hcoord⟩ := Gain.smooth J ht.1 (ht.2.trans (min_le_right _ _)) hstable
    (Tag.channel_analytic e R freq h.analytic)
  obtain ⟨V,hV,hsecond⟩ := hm u
  let ε := (η/2) / (1+V)
  let L := (H+F+1)/ε
  have hε : 0 < ε := div_pos (half_pos hη) (by positivity)
  have hL : 0 < L := div_pos (by positivity) hε
  have hle : H + F ≤ ε * L := by
    rw [show ε * L = H+F+1 from mul_div_cancel₀ _ hε.ne']
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨L,hL,ε,hε,?_⟩
  rintro U ⟨M,_,hc⟩ hu he
  filter_upwards [hsmall t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ u,hsecond] with m hr hv
  intro z l P hready hP a φ X
  have hm' := hready.radius
  have hl : 1 ≤ combine m l := by unfold combine; omega
  have hx : Continuous X := Noise.average_continuous hP.1.vector.continuous ..
  have hs := hr hready ⟨hP.1,hP.2.1,hP.2.2.trans (min_le_left _ _)⟩ a
  have hy := hv hready ⟨hP.1,hP.2.1,hP.2.2.trans (min_le_right _ _)⟩
  have hnew := projected_error hl hx hy hε.le hle (Gain.slope_continuous (hc a))
    (Gain.slope_continuous (hcoord a).1) (hu a) (hcoord a).2 (fun x hx => he x hx a)
  exact hnew.trans ((add_le_add (div_mul_cancel₀ (η/2) (show 1+V ≠ 0 by positivity)).le hs).trans_eq
    (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
