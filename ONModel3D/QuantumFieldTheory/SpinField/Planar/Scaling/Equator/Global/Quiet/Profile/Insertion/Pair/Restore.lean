module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing the magnetic counterterm at the outer hole uses only
a local magnetic price. The signed chain from each smaller hole
is kept intact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

variable {F : Frame} {T : Rate F.ν} {B C a r x l b d σ K H u : ℝ}
    {P : Pricing F.ν B} {z : Site} {f : Point 2 → ℝ}

theorem Ready.paid_counterterm (h : F.Ready P d) (hf : PositiveSource f B)
    (z : Site) (b : ℝ) (ω : Point 2 → ℝ) :
    Paid (F.region z d) (F.site f) (F.insert b z f ω - F.mask b z f (shift z F.A))
      (B * P.magnetic * |F.correction b z ω| * d^(-(3/4:ℝ))) := by
  have hp := h.paid_magnetic hf z
  have hm : |F.correction b z ω * f (F.position z)| ≤ |F.correction b z ω| * B := by
    rw [abs_mul,abs_of_nonneg (hf.range _).1]
    exact mul_le_mul_of_nonneg_left (hf.range _).2 (abs_nonneg _)
  rw [insert_mask,sub_right_comm,sub_self,zero_sub]
  exact ((hp.smul _).neg.mono (mul_le_mul_of_nonneg_right hm hp.nonneg)).mono
    (le_of_eq (by ring))

theorem Chain.restore (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ω : Point 2 → ℝ) (hu : u ∈ Icc l b) :
    Paid (F.region z d) (F.site f) (F.insert u z f ω - F.mask b z f (shift z F.A))
      (F.changeCost P T C K H σ a r x d b +
        B * P.magnetic * |F.correction b z ω| * d^(-(3/4:ℝ))) := by
  have hp := (h.endpoint hl hd hs hσ hr hx he hρ hk hK hf hH hh ω hu).2 b ⟨hu.2,le_rfl⟩
  have hb := hu.1.trans hu.2
  have hbd := (le_mul_of_one_le_left (hl.positive.le.trans hb)
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  exact hp.trans ((hl.extend (hb.trans hbd) hs).paid_counterterm hf z b ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
