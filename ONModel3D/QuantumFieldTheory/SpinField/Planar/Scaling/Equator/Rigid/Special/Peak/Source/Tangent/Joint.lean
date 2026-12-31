module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The length dependence is confined to the scalar multiples
of the two magnetic probes. Keep separate prices for a single
change and a simultaneous change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Cloud Expansion
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (cov)
open Critical
open scoped Topology

structure Joint (G : Frame) (a u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) (M N : ℝ) : Prop where
  weight : IsBoundedObservable (G.weight f)
  left : IsBoundedObservable (leg G a u 0 f ω)
  right : IsBoundedObservable (leg G a v z f ω)
  zero : IsBoundedObservable (G.point 0)
  point : IsBoundedObservable (G.point (G.position z))
  first : |cov G f (G.point 0) (leg G a v z f ω)| ≤ M
  second : |cov G f (leg G a u 0 f ω) (G.point (G.position z))| ≤ M
  both : |cov G f (G.point 0) (G.point (G.position z))| ≤ N

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ} {G : Frame}
    {a l q x b u v t : ℝ} {z : Site} {f g ω : Point 2 → ℝ}

def single (S : Schedule ν B) (b : ℝ) :=
  S.N * (S.P.magnetic * (S.T.margin*b)^(-(3/4:ℝ))) * (S.full*b^(-(4:ℝ)))

def double (S : Schedule ν B) (b : ℝ) :=
  S.N * (S.P.magnetic * (S.T.margin*b)^(-(3/4:ℝ))) * (S.P.magnetic * (S.T.margin*b)^(-(3/4:ℝ)))

theorem joint (S : Schedule ν B) (he : G.ν = ν)
    (h : Line G (he.symm ▸ S) a l q x b u v z f g ω) (ht : |t| ≤ 1) :
    Joint G a u v z (affine f g t) ω (single S b) (double S b) := by
  subst ν
  have hf := h.segment.positive _ ht
  have hu := comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos hf
    S.holder (h.regular _ ht 0 (by simp)) (h.unit 0 (by simp)) h.left
  have hv := comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos hf
    S.holder (h.regular _ ht z (by simp)) (h.unit z (by simp)) h.right
  have hd : l ≤ S.T.margin*b := by
    linarith only [h.left.1,h.left.2,h.range.1.1,S.T.margin_mul h.range.1.1.le]
  have hp := h.ready.extend hd h.small
  have hw := hp.paid_magnetic hf 0
  rw [Frame.position_zero] at hw
  have hx := hp.paid_magnetic hf z
  have hy := h.pairing _ ht
  refine ⟨Frame.covered_weight hp.smooth hf.toCompactSource,hu.1.bounded,hv.1.bounded,
    hw.bounded,hx.bounded,hy.cov hw hv.1,?_,hy.cov hw hx⟩
  rw [single,mul_right_comm]
  exact hy.cov hu.1 hx

variable {M N : ℝ} {η : Point 2 → ℝ}

def offset (G : Frame) (a u : ℝ) (z : Site) (f ω η : Point 2 → ℝ) :=
  (G.correction u z η - G.correction u z ω) / a * f (G.position z)

theorem shifted (G : Frame) (a u : ℝ) (z : Site) (f ω η : Point 2 → ℝ) :
    leg G a u z f η =
      leg G a u z f ω - offset G a u z f ω η • G.point (G.position z) := by
  funext σ
  simp only [leg,Frame.insert,offset,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,div_eq_mul_inv]
  ring

theorem Joint.change (h : Joint G a u v z f ω M N) (η : Point 2 → ℝ) :
    G.pair u v z f η / a^2 - G.pair u v z f ω / a^2 =
      let c := offset G a u 0 f ω η
      let d := offset G a v z f ω η
      (-c) * cov G f (G.point 0) (leg G a v z f ω)
        - d * cov G f (leg G a u 0 f ω) (G.point (G.position z))
        + c*d * cov G f (G.point 0) (G.point (G.position z)) := by
  rw [pair_leg,pair_leg,shifted _ _ _ _ _ ω η,shifted _ _ v _ _ ω η,Frame.position_zero,
    cov_difference h.weight h.left h.right h.zero h.point]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
