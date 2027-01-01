module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single polynomial in the visit budget for the true
two-hole difference and endpoint terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

open UnitPrice (Ready high)
variable {X A d β η P T V N₀ : ℝ} {b' : Point 2 → ℝ}

def fee (T A V Z H : ℝ) :=
  T*Chart.tariff A*(V*bill Z)+2*paidTotal Z H

theorem fee_positive (ht : 1 ≤ T) (ha : 1 ≤ A) (hv : 1 ≤ V)
    (hZ : 0 < Z) (hh : 0 < H) : 0 < fee T A V Z H := by
  have := one_pos.trans_le ht
  have := one_pos.trans_le hv
  have := Chart.tariff_pos ha
  have := bill_pos hZ
  have := paidTotal_pos hZ hh
  unfold fee
  positivity

theorem degree_large (n : ℕ) : 87 ≤ degree n+2 := by unfold degree; omega

namespace Center

variable (h : Center F Y w M a q p C l d e A E X K P α β n L ℓ c x ω U Z η V k m)
include h

theorem bound (hg : Test 1 x g) (hs : Signed T) (i : Fin 3) :
    |read F w ω g i-read F (shrink w ℓ) ω g i| ≤
      fee T A V Z (Inward.amount Y)*U^(degree n+2)*a^2/ℓ^m := by
  have hb := h.basis
  have hl := hb.positive
  have hu := hb.ready.one.trans h.first
  have hv := one_pos.trans_le hu
  have hw := one_pos.trans_le h.cost
  have hz := bill_pos h.active
  have hp := paidTotal_pos h.active (Inward.amount_pos Y)
  have he := (h.marked hg i).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (degree_large n))
      (by positivity : 0 ≤ 2*paidTotal Z (Inward.amount Y))) (pow_pos hl m).le)
  refine (hb.combine hg hs (by positivity) (h.checked i) he).trans_eq ?_
  unfold fee
  ring

end Center
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
