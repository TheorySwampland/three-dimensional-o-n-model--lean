module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Counter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the unit counterterm after moving the magnetic unit, without an aperture-dependent reference error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
variable {ν : Construction.Mesh.Grid.Law}

def amplitude (a q s : ℝ) := a*exp (q*s)

def shiftPrice (T : Rate ν) (K ε : ℝ) :=
  (|T.trace K|+|T.noise K|)*dyadicCost ε

theorem shiftPrice_nonneg (T : Rate ν) (K : ℝ) (he : 0 < ε) :
    0 ≤ shiftPrice T K ε :=
  mul_nonneg (by positivity) (zero_le_one.trans (dyadicCost_ge he))

theorem change (h : Source.Cloud.Slice F K a q d l)
    (T : Rate F.ν) (he : 0 < ε) (hq : q ≤ ε) (hb : u ∈ Icc l 1)
    (ω : Point 2 → ℝ) :
    |F.correction u 0 ω-F.correction 1 0 ω| ≤ shiftPrice T K ε * a * u^(-ε) := by
  have hu := (exp_pos _).trans_le (h.scale.trans hb.1)
  have hd := (exp_le_exp.mpr (by linarith only [h.sign] : -d ≤ -(d/8))).trans h.error
  have hp := ((h.chain T).slice hb.1 le_rfl).correction hu hb.2 le_rfl he hq 0 ω
  have hh : T.trace K*a + T.noise K*exp (-d) ≤ (|T.trace K|+|T.noise K|)*a := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) h.size.le)
      (mul_le_mul (le_abs_self _) hd (exp_pos _).le (abs_nonneg _))
  unfold shiftPrice
  rw [mul_right_comm _ (dyadicCost ε) a]
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (zero_le_one.trans (dyadicCost_ge he)))
    (rpow_nonneg hu.le _))

theorem correction_price (h : Ground F M c K a q l) (T : Rate F.ν)
    (hs : 0 ≤ s) (hd : 8*s ≤ c*M) (hl : l ≤ exp (-s)) (he : 0 < ε) (hq : q ≤ ε)
    (hJ : 0 ≤ J) (hw : 0 ≤ ω 0)
    (h₀ : |F.coefficient 1 (s + ω 0)| ≤ J*a*exp (ε*(s+ω 0))) :
    |(rebase F s).correction 1 0 ω / amplitude a q s| ≤
      (J+shiftPrice T K ε)*exp (ε*(s+ω 0)) := by
  have hh := h.slice hs hd
  have ha : 0 < amplitude a q s := hh.size
  have hp := change hh T he hq ⟨hl,exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩ ω
  have hx : (rebase F s).correction (exp (-s)) 0 ω = F.coefficient 1 (s+ω 0) := by
    rw [Frame.correction,Frame.position_zero,← mul_one (exp (-s)),count,Frame.coefficient]
    simp only [rebase,add_assoc]
  rw [hx,← exp_mul,neg_mul_neg] at hp
  have hb := le_mul_of_one_le_right h.size.le (one_le_exp (mul_nonneg h.exponent.1 hs))
  have hu := shiftPrice_nonneg T K he
  have ht : exp (s*ε) ≤ exp (ε*(s+ω 0)) := exp_le_exp.mpr
    (by rw [mul_comm s]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) he.le)
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hJ) (exp_pos _).le)
  have h₂ := hp.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg hu ha.le))
  unfold amplitude
  have h₃ := abs_sub_le (0:ℝ) (F.coefficient 1 (s + ω 0)) ((rebase F s).correction 1 0 ω)
  rw [zero_sub,abs_neg,zero_sub,abs_neg] at h₃
  exact (h₃.trans (add_le_add h₁ h₂)).trans_eq (by
    rw [← add_mul,← add_mul,mul_right_comm]
    rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
