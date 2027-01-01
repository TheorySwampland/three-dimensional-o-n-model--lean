module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pair either endpoint with a point sensor without weakening the radial gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Endpoint

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Moment.Trial (Run)
open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {j : Site} {d e V : ℝ}

variable {f' : Point 2 → ℝ} {mode : Mode} {flag : Bool}


def cash (S : Schedule ν B) := S.full + S.fee + B*S.P.magnetic

theorem charge : B*S.P.magnetic ≤ cash S :=
  le_add_of_nonneg_left (add_nonneg S.full_nonneg S.fee_nonneg)

theorem cash_nonneg : 0 ≤ cash S :=
  (mul_nonneg S.field S.P.magnetic_pos.le).trans charge

theorem full : S.full ≤ cash S :=
  (le_add_of_nonneg_right S.fee_nonneg).trans (le_add_of_nonneg_right
    (mul_nonneg S.field S.P.magnetic_pos.le))

theorem fee : S.fee ≤ cash S :=
  (le_add_of_nonneg_left S.full_nonneg).trans (le_add_of_nonneg_right
    (mul_nonneg S.field S.P.magnetic_pos.le))

def exponent (flag : Bool) : ℝ := if flag then 3/4 else 25/8

theorem exponent_le (flag : Bool) : exponent flag ≤ 4 := by
  cases flag <;> norm_num [exponent]

variable (h : Line F S a l q X b u v z f 0 ω)
include h

theorem marked (hj : j ∈ ({0,z} : Finset Site)) (hq : q ≤ 1/8)
    (hf : PositiveSource f' B) (hs : Source.Cloud.Regular f' (F.position j) S.σ S.H b)
    (hw : t ∈ Icc l b) (flag : Bool) :
    Paid (F.region j (S.T.margin*b)) (F.site f') (sensor F a t j ω flag f')
      (cash S*b^(-exponent flag)) := by
  have hb := h.range.1.1
  cases flag
  · exact (leg h hj hq hf hs hw).mono (mul_le_mul_of_nonneg_right full (by positivity))
  rw [sensor,ite_eq_left rfl]
  refine ((magnetic h hf j).smul (f' (F.position j))).mono ?_

  rw [abs_of_nonneg (hf.range _).1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (hf.range _).2 S.P.magnetic_pos.le).trans charge) (rpow_nonneg hb.le _)

theorem nearby (hq : q ≤ 1/8) (hm : Active mode) (hf : PositiveSource f' B)
    (hs : ∀ j ∈ ({0,z} : Finset Site), Source.Cloud.Regular f' (F.position j) S.σ S.H b)
    (hp : F.Pairing f' z (S.T.margin*b) (S.T.margin*b) S.N) :
    |pair F a u v z f' ω mode| ≤ S.N*cash S*cash S*b^(-(31/8:ℝ)) := by
  have hx := marked h (by simp) hq hf (hs 0 (by simp)) h.left mode.1
  have hy := marked h (by simp) hq hf (hs z (by simp)) h.right mode.2
  have hn := S.separate
  have hc := cash_nonneg (S := S)
  have he : -(31/8:ℝ) ≤ -exponent mode.1 + -exponent mode.2 := by
    rcases mode with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [exponent]
    simp [Active] at hm
  refine (hp.cov hx hy).trans ?_
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge h.range.1.1 h.range.1.2 he)
    (mul_nonneg (mul_nonneg hn hc) hc))
  rw [rpow_add h.range.1.1]
  ring

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
