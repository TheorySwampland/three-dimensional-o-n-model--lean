module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bounds
import Mathlib.Tactic.Linarith

/-! A single chain from the innermost physical aperture up to
unit radius suffices. It controls every later choice of a leg,
a comparison hole and a fixed outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Critical Stress.Fixed

structure Slice (G : Frame) (C a r x l : ℝ) : Prop where
  chain : ∀ T : Rate G.ν, G.Chain T C a r x l 1
  size : 0 < a
  power : r ≤ 1
  sign : 0 ≤ x
  error : exp (-(x/8)) ≤ a
  scale : exp (-(x/8)) ≤ l
  small : G.ρ ≤ l^2

def Regular (f : Point 2 → ℝ) (p : Point 2) (σ H b : ℝ) : Prop :=
  ∀ y, dist y p ≤ 34*b → |f y - f p| ≤ H * dist y p ^ σ

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {B : ℝ} {G : Frame} {P : Pricing ν B} {T : Rate ν}
    {C K H σ d a r x m l b v : ℝ} {z : Site} {f ω : Point 2 → ℝ}

theorem Slice.leg (h : Slice G C a r x l) (hp : Prepared P G l)
    (hb : b ≤ 1) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2)
    (hk : Edge K) (hK : 0 < K) (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : Regular f (G.position z) σ H b)
    (hc : |G.correction b z ω/a| ≤ m) (hv : v ∈ Icc l b) :
    Paid (G.region z d) (G.site f) (leg G a v z f ω) (fullCost P T C K H σ d m) ∧
    ∀ y ∈ Icc v b, Paid (G.region z d) (G.site f)
      (leg G a v z f ω - leg G a y z f ω) (diffCost P T C K H σ d * (y/d)^(σ/2)) := by
  have he := hp.state
  subst ν
  have h₁ : G.Ready P l := ⟨hp.time,hp.smooth,hp.fine,hp.room,hp.small⟩
  have h₂ := (h.chain T).slice (le_refl l) hb
  have h₃ : d ∈ Ioc (0:ℝ) 1 := by
    have ht := T.margin_mul ((h₁.positive.trans_le hv.1).trans_le hv.2).le
    constructor <;> linarith only [ht,h₁.positive,hv.1,hv.2,hd,hs]
  obtain ⟨h₄,h₅⟩ := h₂.endpoint h₁ hd hs hσ hr h.sign h.scale h.small hk hK hf hH hh ω hv
  refine ⟨(h₄.smul a⁻¹).mono (fullCost_le P T h₃ h.size h.power h.error hc), fun y hy => ?_⟩
  rw [leg,leg,← smul_sub]
  exact ((h₅ y hy).smul a⁻¹).mono
    (diffCost_le P T h₃ h.size h.power h.error ((h₁.positive.le.trans hv.1).trans hy.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
