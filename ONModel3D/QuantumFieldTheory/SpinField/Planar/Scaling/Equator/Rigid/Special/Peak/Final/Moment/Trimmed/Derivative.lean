module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Controlled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A difference of two true affine derivatives for a nonnegative
test. The interpolation loss is paid by doubling the requested
order of decay. -/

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

theorem sqrt_power (hl : 0 < ℓ) (m : ℕ) :
    ((ℓ^(2*m))⁻¹)^(1/2:ℝ) = (ℓ^m)⁻¹ := by
  rw [inv_rpow (by positivity),← sqrt_eq_rpow,mul_comm 2 m,pow_mul,
    Real.sqrt_sq (pow_nonneg hl.le _)]

def Travel (η α : ℝ) (n : ℕ) (A : ℝ) :=
  ∀ {F : Frame} {B : ℝ} {G : Primitive.Control} {Y : Shell F.ν B G} {w : Window} {a q p C l H U D E K ℓ Z M : ℝ}
      {f f' g ω : Point 2 → ℝ} {k m : ℕ} {i : Fin 3}
      (h : Pair F Y w M a q p C l H U D E K ℓ Z (order k m) f f' g ω),
      Y.η = η → 0 < F.ρ → IsBoundedObservable F.A → CompactSource g →
      65 ≤ (n:ℝ)*(Y.σ/2) → (2*m:ℕ) ≤ (k:ℝ)*Y.η → (2*m:ℕ) ≤ (k:ℝ)*α →
      Tails F w a f ω g 1 i U E α → SeriesOn h.long → SeriesOn h.short →
      |derivative F w a f ω 1 i g - derivative F (shrink w ℓ) a f' ω 1 i g| ≤
        A*bill Z*U^(degree n+2)/ℓ^m

theorem derivatives {η : ℝ} (hY : 0 < η) (hα : 0 < α) (n : ℕ) :
    ∃ A ≥ (1:ℝ), Travel η α n A := by
  obtain ⟨A,hA,ha⟩ := transfer (exponent_pos n hY hα)
  refine ⟨16*A,by linarith only [hA],?_⟩
  intro F B G Y w a q p C l H U D E K ℓ Z M f f' g ω k m i h hη hρ hA hg hn hk hk' ht hs hs'
  subst η
  have hl := length_pos h
  have hu := unit h
  have hp := one_pos.trans_le hu
  have hZ := h.positive
  have hv := bill_pos hZ
  have hm : (ℓ^(2*m))⁻¹ ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [h.radius]))⟩
  have hf := (Trial.source_zero h.long.data).toCompactSource
  have hf' := (Trial.source_zero h.short.data).toCompactSource
  have hh := ha hρ hA hf hf' hg (by linarith only [hu] : 1 ≤ 4*U)
    (by positivity : 0 ≤ bill Z*U^(degree n)) hm
    (partition_bound hs) (partition_bound hs')
    (controlled h.long hs hn hZ hα ht)
    (controlled h.short hs' hn hZ hα (tails h α 1 i))
  refine le_trans (hh ?_) (le_of_eq ?_)
  · intro t h₀
    exact (small_change h h₀ ht hα hk hk').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 50000))
        (pow_le_pow_right₀ hu (degree_le n)) (by positivity) hv.le) hm.1.le)
  rw [sqrt_power hl,pow_add]
  ring

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
