module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Adjacent.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Adjacent.Points
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Measure a pair of exterior sites at two different radii against a common central annulus. Both evaluations use the original negative layer and the same central direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent

set_option maxHeartbeats 1800000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Filter Finset Reference Real TreeJet WordJet
open Density.Paired
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed domain)
open Lag.Puncture
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j k s c N R P d d' : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {mark : Fin 2 → A → ℝ} {p p' : Site} {x : X}
    {hb : Baseline U s (-(j:ℤ))} {hc : Meet.Mixing.Interior K}
    {θ H G : ℝ}

local notation "S₀" => domain m (c*j)
local notation "Q₀" => table hb (domain m (c*j)) x
local notation "D₀" => (TreeJet.Layout.outer m ((c*j)^N) R 0 : Set Site)
local notation "r₀" => Arm.test θ k j
local notation "μ₀" => demand (price θ) G ((P:ℝ)+2)
local notation "e₀" => exp (-(μ₀)*j)

open Relay.Positive (divisor)

theorem area (ha : Input hc mark hb x c N k (P+2) θ (price θ) H G)
    (hg : 0 ≤ G) (hG : H ≤ G) (he : θ ∈ Set.Ioc (0:ℝ) 1)
    (h : Placed m N (c*j) R 0)
    (a : Outward.Place m c j d p) (a' : Outward.Place m c j d' p')
    (hd : ‖p‖ = (d:ℝ)) (hd' : ‖p'‖ = (d':ℝ)) (h₁ : R ≤ d) (h₂ : R ≤ d')
    {F Z : (↥S₀ → A) → Direction}
    {f g : Entry.Output A (TreeJet.Layout.report m ((c*j)^N) R 0) → Direction}
    (hf : Prediction Q₀ k r₀ D₀ (h.sample hc) F f (exp (G*j)) e₀)
    (hz : Prediction Q₀ k r₀ D₀ (h.sample hc) Z g (exp (G*j)) e₀) :
    let O := Axial.point mark (divisor mark U s (-(j:ℤ)) x d) 0 (⟨p,a.point⟩ : ↥S₀)
    let R' := Axial.point mark (divisor mark U s (-(j:ℤ)) x d') 0 (⟨p',a'.point⟩ : ↥S₀)
    Result k j j θ (price θ) (total (price θ) G) ((P:ℝ)+2)
      (Wedge.area Q₀ (h.sample hc) k r₀ f g)
      ((Q₀).law (O*F)) ((Q₀).law (O*Z)) ((Q₀).law (R'*F)) ((Q₀).law (R'*Z)) := by
  obtain ⟨_,_,hdepth,hcst,hp⟩ := ha
  simp only [Nat.cast_add,Nat.cast_ofNat] at hcst hp
  obtain ⟨u,hu,hu'⟩ := hp d p a 0
  obtain ⟨v,hv,hv'⟩ := hp d' p' a' 0
  have h₀ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg (α := ℝ) j))
  have h₃ := apart h a (by rwa [sub_zero]) h₁
  have h₄ := apart h a' (by rwa [sub_zero]) h₂
  have h₅ := paired_leg h a hc le_rfl hcst h₃
  have h₆ := paired_leg h a' hc le_rfl hcst h₄
  have hε : e₀ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold demand price; positivity))
      (Nat.cast_nonneg _))
  exact result (points hf hz (hu.mono (Set.Subset.refl _) h₀ le_rfl)
      (hv.mono (Set.Subset.refl _) h₀ le_rfl) h₃ h₄ h₅ h₆ (Real.one_le_exp (by positivity))
      hε ((by norm_num : (1:ℝ) ≤ 4).trans hdepth) hu' hv')
    a.initial.first.positive he (Paired.nonneg ..) hdepth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent
end
