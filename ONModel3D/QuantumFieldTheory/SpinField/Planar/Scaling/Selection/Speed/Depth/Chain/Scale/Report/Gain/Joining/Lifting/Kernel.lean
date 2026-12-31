module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Spatial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend a local kernel estimate to a localized input with zero
asymptotic coordinate, and produce the corrected local estimate for
every cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable {f : Frame x F} {N : ℕ}

def reserve (C H : ℝ) := 1+C*(C*H)

theorem reserve_le (hC : 0 ≤ C) (hH : 0 ≤ H) : 1 ≤ reserve C H :=
  le_add_of_nonneg_right (by positivity)

namespace Coordinates

variable (w : f.Coordinates a N C)

omit [Nonempty A] in
/-- The inaccurate zero coordinate is paid before iterating the step. -/
theorem residual (hc : 0 < c) (hC : 0 ≤ C) (hE : Envelope a c H)
    (hk : 2 ≤ k) (hs : ∀ z, NormLE p k (C*‖z‖) (f.seed z))
    (hv : Slim x.strict k c D V) (ht : Tendsto (w.observe V) atTop (𝓝 0)) (n : ℕ) :
    NormLE p k ((1-exp (-(c/2)))⁻¹*exp (-(c/2*n))*(reserve C H*D))
      (V - (lo x.strict n V - f.seed (w.observe V n))) := by
  have hu := (hv.mono (half_le_self hc.le) le_rfl).tail hk (half_pos hc) n
  have hr := (hs (w.observe V n)).mono (mul_le_mul_of_nonneg_left (w.tail hC hc hE hk hv ht n) hC)
  rw [show V - (lo x.strict n V - f.seed (w.observe V n)) =
      V - lo x.strict n V + f.seed (w.observe V n) by abel]
  refine (NormLE.add hu hr (by omega)).mono (le_of_eq ?_)
  unfold reserve seriesCost
  ring

variable {w} {L : ℕ}

theorem Kernel.extend (h : w.Kernel k d) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hE : Envelope a c H)
    (hL : Spectrum.Cut m (a+a) d (polynomial N a C) (c/2) P L)
    (hs : ∀ z, NormLE p (4*k) (C*‖z‖) (f.seed z))
    (ha : Admitted x V) (hv : Slim x.strict (4*k) c D V)
    (ht : Tendsto (w.observe V) atTop (𝓝 0)) (t : ℕ) :
    NormLE p k (P*exp (-(d/2*t))*(reserve C H*D)) ((x.step^t) V) := by
  let n := L*t
  let W := lo x.strict n V - f.seed (w.observe V n)
  have hD := hv.nonneg
  have hr := hD.trans (le_mul_of_one_le_left hD (reserve_le hC hH))
  have hu := h.power hk hC hs (ha.localize n) (Spectrum.cut_fixed x n V)
    ((show NormLE p (4*k) D (lo x.strict n V) from
      lp_localize x.strict (by omega) _ hv.whole).mono (le_mul_of_one_le_left hD (reserve_le hC hH))) t
  have hy := Spectrum.power_bound x (by omega : 0 < k)
    (w.residual hc hC hE hk (fun z => lp_exponent (by omega) (hs z))
      (slim_lower hv (by omega) (by omega : k ≤ 4*k)) ht n) t
  have he : (x.step^t) W + (x.step^t) (V-W) = (x.step^t) V := by
    rw [map_sub (x.step^t) V W,add_sub_cancel]
  rw [← he]
  refine (hu.add hy (by omega)).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hL t) hr)
  unfold n
  ring

theorem Kernel.correct (h : w.Kernel k d) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hs : ∀ z, NormLE p (4*k) (C*‖z‖) (f.seed z))
    (h₀ : C ≤ R) (h₁ : polynomial N a C ≤ R) (hd : 0 < d) :
    f.High k (a+a) (d/2) R := by
  intro r V ha hr D hv
  have hD := lpNorm_nonneg.trans hv.2
  have hR := hC.trans h₀
  have he : (1+(r:ℝ))^a ≤ (1+(r:ℝ))^(a+a) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)) (by omega)
  refine ⟨w.read r V,(w.norm hC hr (by omega) hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul h₀ he (by positivity) hR) hD),fun t => ?_⟩
  refine (h.power hk hC hs ha hr hv t).mono (mul_le_mul_of_nonneg_right ?_ hD)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hd.le)
      (Nat.cast_nonneg t)))) (Real.exp_pos _).le (by positivity)

end Coordinates

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
