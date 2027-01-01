module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Instantiate the common center comparison at the enlarged
radius, then remove the radius from the conclusion. -/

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

variable {Q A' : ℝ}

def scale (P T : ℝ) (n : ℕ) := index P T*(degree n+2:ℕ)

def price (T A V Z H K R : ℝ) (n : ℕ) :=
  fee T A V Z H*(K+R+4)^(degree n+2)

theorem scale_one (hp : 1 ≤ P) (T : ℝ) (n : ℕ) :
    1 ≤ scale P T n := one_le_mul_of_one_le_of_one_le (index_large hp T)
  (by exact_mod_cast (show 1 ≤ degree n+2 by omega))

theorem price_pos (ht : 1 ≤ T) (ha : 1 ≤ A) (hv : 1 ≤ V)
    (hZ : 0 < Z) (hh : 0 < H) (hk : 1 ≤ K) (hr : 1 ≤ R) (n : ℕ) :
    0 < price T A V Z H K R n := by
  have hp := fee_positive ht ha hv hZ hh
  have := one_pos.trans_le hk
  have := one_pos.trans_le hr
  unfold price
  positivity

variable (h : Basis F Y w M a q p C l d e A E X K P α β n L ℓ c x ω)
include h

namespace Basis

theorem compute (hr : 1 ≤ R) (ht : 1 ≤ T) (hη : 0 < η)
    (hs : TailAt F w a d R T η)
    (hZ : 0 < Z) (he : Shelter.Exterior F.ν S ψ O (Chart.floor A) Z W (order k m) N)
    (hn : 2*(N:ℝ) ≤ M) (hv : Shelter.Visit F.ν S ψ O F w.f)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η) (hk' : (2*m:ℕ) ≤ (k:ℝ)*min α η)
    (hd : Travel Y.η α n V) (hV : 1 ≤ V) (hq : Signed Q)
    (hg : Test 1 x g) (i : Fin 3) :
    |read F w ω g i - read F (shrink w ℓ) ω g i| ≤
      price Q A V (loss Z W (order k m)) (Inward.amount Y) K R n*a^2*L^(scale P T n)/ℓ^m := by
  obtain ⟨h₁,h₂,h₃⟩ := covers h.ready.one hr h.ready.cost h.range.size T
  obtain ⟨h₄,h₅⟩ := both h.ready.one hr h.ready.cost ht h.range.size h.center h.target
  have hh : Center F Y w M a q p C l d e A E X K P α β n L ℓ c x ω
      (budget K R P T L) (loss Z W (order k m)) η V k m :=
    ⟨h,h₁,h₃,h₄,hη,hk,
      hk'.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg _)),
      hk'.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg _)),
      hs L c x h.range ω h.shape _ h₂ h₅,hd,hV,loss_pos hZ W _,
      fun _ h₀ h₆ => h.screen hZ he hn hv h₀ h₆⟩
  refine (hh.bound hg hq i).trans_eq ?_
  have hl := zero_le_one.trans h.range.size
  rw [price,budget,mul_pow,scale,rpow_mul_natCast hl]
  ring

end Basis
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
