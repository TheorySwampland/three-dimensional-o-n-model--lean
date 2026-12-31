module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each mean uses the fixed outer radius, independently of the
distance between the marked sites. The coefficient at unit radius
may be bounded using the calibrated magnetic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {ν : State} {F : Frame} {T : Rate F.ν} {B C K H σ u l q x a η μ δ G : ℝ}
    {P : Pricing F.ν B} {z : Site} {f ω : Point 2 → ℝ}

def meanUnit {B : ℝ} (P : Pricing ν B) (T : Rate ν) (C K H σ G η μ δ : ℝ) :=
  (Short.scalar P T C + Short.fee P T C K H σ) * (δ^(-(3+η)) + 1) +
    B*P.magnetic*countUnit T C G η μ*δ^(-(3/4:ℝ))

theorem Chain.mean_bound (h : F.Chain T C a q x l 1)
    (hl : F.Ready P l) (hm : μ ∈ Ioc (0:ℝ) 1) (hd : T.margin*μ = δ) (hs : 8*δ ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hq : q ≤ η) (hη : 0 < η) (hr : q ≤ σ/2)
    (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l) (ha : exp (-(x/8)) ≤ a)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*μ →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (hc : |F.correction 1 z ω| ≤ G*a) (hu : u ∈ Icc l μ) :
    |F.mean f (F.insert u z f ω)| ≤ meanUnit P T C K H σ G η μ δ * a := by
  have hu' := hu.1.trans hu.2
  have h₀ := h μ ⟨hu',hm.2⟩ μ ⟨le_rfl,by linarith only [hm.1]⟩
  have hb := (hf.range 0).1.trans (hf.range 0).2
  have hδ := mul_pos (by linarith only [T.margin_ge] : 0 < T.margin) hm.1 |>.trans_le hd.le
  have h₁ := ((h.slice le_rfl hm.2).endpoint hl hd hs hσ hr hx he hρ hk hK hf
    hH hh ω hu).1
  have h₂ := h.count_bound (r := 1) ⟨one_pos,le_rfl⟩ hm (by simpa using hu') hη hq
    ((exp_le_exp.mpr (by linarith only [hx] : -x ≤ -(x/8))).trans ha) hc
  have h₃ : |F.correction μ z ω| ≤ countUnit T C G η μ*a := by simpa using h₂.le
  have h₄ := rpow_le_rpow_of_exponent_ge hδ (by linarith only [hs] : δ ≤ 1)
    (by linarith only [hq] : -(3+η) ≤ -(3+q))
  have h₅ := Short.fee_nonneg P T hb h₀.cost hK hH hσ.1
  have h₆ : 0 ≤ Short.scalar P T C := by
    have := P.wall.pos
    have := h₀.cost
    unfold Short.scalar
    positivity
  refine (paid_mean P.free hl.smooth hf.toCompactSource hf.nonneg h₁).trans ?_
  unfold endpointCost Short.cost meanUnit
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₄ h₀.size) ha) (add_nonneg h₆ h₅))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (mul_nonneg hb P.magnetic_pos.le)) (by positivity : 0 ≤ δ^(-(3/4:ℝ))))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
