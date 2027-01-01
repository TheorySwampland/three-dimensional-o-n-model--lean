module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Paid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control of one summand on a common annulus. If the test
radius is bounded, the unweighted estimate suffices. -/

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

def delta (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (t : ℝ) (z : Site) := single F w a (affine f g t) ω z (false,false) - single F w a f ω z (false,false)

theorem delta_eq (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (t : ℝ) (z : Site) :
    delta F w a f ω g t z =
      (F.pair w.u w.v z (affine f g t) ω - F.pair w.u w.v z f ω)/a^2 := by
  rw [delta,plain,plain,sub_div]

def Screened (F : Frame) (w : Window) (f f' g : Point 2 → ℝ) (ℓ Z : ℝ) (j : ℕ) :=
  1 ≤ Z/ℓ^j ∨ ∀ t ∈ Icc (0:ℝ) 1, Protected F w (affine f g t) (affine f' g t) ℓ Z j

def allowance (R Z ℓ : ℝ) (j : ℕ) := 4*(Z/ℓ^j*R^70)

theorem radial (hr : 1 ≤ R) (hZ : 0 < Z) (hl : 0 < ℓ) (j : ℕ) :
    Z/ℓ^j*(R^34)^2 ≤ allowance R Z ℓ j/4 := by
  rw [allowance,← pow_mul,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)

theorem modest (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) (hZ : 1 ≤ Z/ℓ^j) :
    |delta F w a f ω g t z| ≤ allowance R Z ℓ j/2 := by
  rw [delta_eq]
  exact (Guard.difference h ht hd).trans (by
    unfold allowance
    linarith only [mul_le_mul_of_nonneg_right hZ (show 0 ≤ R^70 by positivity),show 0 ≤ R^70 by positivity])

theorem near (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (h' : Guard.Room F Y (shrink w ℓ) M a q p C l H R f' g ω z)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) (hl : 0 < ℓ)
    (he : Screened F w f f' g ℓ Z j) (hZ : 0 < Z) :
    |delta F w a f ω g t z - delta F (shrink w ℓ) a f' ω g t z| ≤ allowance R Z ℓ j := by
  rcases he with he|he
  · exact (abs_sub ..).trans ((add_le_add (modest h ht hd he)
      (modest h' ht hd he)).trans_eq (by ring))
  have hk (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |single F w a (affine f g t) ω z (false,false) - single F (shrink w ℓ) a (affine f' g t) ω z (false,false)| ≤
        allowance R Z ℓ j/2 := by
    obtain ⟨_,hu,hv⟩ := Guard.limits h.packet
    have hh := joint_le (he t ht) hu hv h.inner hZ (paid h ht hd (false,false)) (paid h' ht hd (false,false))
    exact hh.trans (by linarith only [radial (le_trans (by norm_num) h.budget.base) hZ hl j])
  have hh := hk 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,affine,zero_smul,add_zero,add_zero] at hh
  rw [delta,delta,sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (hk t ht) hh).trans_eq (by ring))

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
