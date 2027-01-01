module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Receive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Move to the requested time and absorb the small correction
from the center coefficient into the change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C r B : ℝ}

open Seam (Scheme Receiver width opening open_mem pointCost scaleFee growth k site drive_bound)
open Source.Strong (Placement)
open Equator.Quiet.Profile.Insertion (PositiveSource cut_zero)

variable {E : Scheme F.ν}

open Seam (Room rebase resize amplitude loss k_rebase)
variable {c : ℝ}

def cost {ν : Construction.Mesh.Grid.Law} (E : Scheme ν) (C r : ℝ) (n : ℕ) :=
  max 1 (128*|price E C r n|)

theorem cost_ge {ν : Construction.Mesh.Grid.Law} (E : Scheme ν) (C r : ℝ) (n : ℕ) :
    1 ≤ cost E C r n := le_max_left ..

theorem reprice (h : Room F w E M c a q)
    (hh : v ≤ M/2) (hd : 8*v ≤ c*M) (hu : w.v ≤ exp (-v)*w.u)
    (hf : L ≤ exp (-v)*w.f) (hc : 0 ≤ C) (hr : 1 ≤ r)
    (hσ : σ ∈ Ioc (0:ℝ) 1) (hL : 1 ≤ L)
    (h₀ : σ*L^2 ≤ 1/cost E C r n)
    (hx : L ≤ ‖x‖) (hv : v ∈ Icc 0 (log (D σ x)))
    (he : (rebase F v).ρ ∈ Ioc (0:ℝ) 1 → Screen (rebase F v) E.B C r L n) :
    |k F w v σ x| ≤ cost E C r n*a*L^(-(n:ℝ))*σ^(-(100:ℝ))*(1+‖x‖)^(-(4:ℝ)) := by
  have hi := h.receive hv.1 hh hd hu (hL.trans hf)
  have hw : (resize w v).u ≤ opening E :=
    (mul_le_of_le_one_left ((exp_pos _).le.trans (h.base.radius.trans h.margin))
      (exp_le_one_iff.mpr (neg_nonpos.mpr hv.1))).trans h.ordered
  have hp := charge hi hσ.1 hw hL hx (h₀.trans (div_le_self zero_le_one (cost_ge ..))) hf hc hr
    (he ⟨(fine hi).1,(fine hi).2.trans (by norm_num)⟩)
  rw [k_rebase,zero_add] at hp
  have ha := h.base.size
  have hσ' := hσ.1
  have hl := zero_lt_one.trans_le hL
  have hi' := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hσ'.le (quadratic_nonneg x))
  have hg : exp (q*v) * exp (loss*v) ≤ exp (v/32) := by
    rw [← exp_add,exp_le_exp]
    have hb := mul_le_mul_of_nonneg_right h.speed hv.1
    unfold loss at *
    linarith only [hb]
  refine hp.trans (le_trans ?_
    (finish (B := |price E C r n|) hσ hv.2 hl ha.le (abs_nonneg _) (le_max_right ..)))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [growth,Seam.amplitude]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self (price E C r n))
      (pow_nonneg hl.le n)) (by positivity : 0 ≤ a*exp (q*v)))
    (by positivity : 0 ≤ (1+σ)*exp (loss*v))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
