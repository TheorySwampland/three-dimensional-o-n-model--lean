module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform screening of the response. The radius used in the real
estimate may grow with the desired order. Only the order of screening,
not the exponent on the visit resources, grows with it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

open Source.Expansion (Series)
open Moment.Interpolate (Controlled)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {m k N j : ℕ} {W b₀ Z α A : ℝ} {z : Site}

theorem screen (hη : 0 < η) (hα : 0 < α) (n : ℕ) :
    ∃ P : ℕ, ∀ m : ℕ, ∃ j : ℕ, ∀ Z > (0:ℝ), ∃ A ≥ (1:ℝ),
      Screen.Target η α n P m j Z A := by
  have hp : 0 < ((degree n:ℝ)+4)/min η α := div_pos (by positivity) (lt_min hη hα)
  obtain ⟨A,hA,ha⟩ := Interpolate.forward hp (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
  refine ⟨Screen.power n,fun m => ?_⟩
  obtain ⟨k,hk,hk'⟩ := Screen.choose hη hα m
  refine ⟨Screen.order k m,fun Z hZ => ?_⟩
  let D₀ := max (2*A*Screen.bill Z) (1+27*9^3*Z)
  have hd : 1 ≤ D₀ := (le_add_of_nonneg_right (by positivity)).trans (le_max_right ..)
  refine ⟨D₀,hd,?_⟩
  intro F B G Y w M a q p C l H U D E K f g ω c x J ν S p₀ O N W b₀
    hY hn h hj hg hg' hc hν hN hW hO hb i
  have hw := Screen.window h hj hg hg' hc hν hN hW hO hb
  have h₁ := Screen.one hw
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := zero_lt_one.trans_le h.resources.inner.one
  have h₄ := Screen.bill_pos hZ
  constructor
  · intro hA' hcg he ht
    have hm := (he U le_rfl).mass
    have ht' := Screen.controlled hw hZ hα hn he ht
    rw [hY] at ht'
    have hq : (W^(2*m))⁻¹ ∈ Ioc (0:ℝ) 1 :=
      ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ h₁)⟩
    have hs := ha (by positivity) hq ht'
      (fun t hv => Screen.field hw hZ n hα (by rwa [hY]) hk' ht hm hv)
    obtain ⟨_,hR,_⟩ := h.packet.common
    have hd' := hs.derivative (derivative_weighted hR.ready.smooth hA'
      (Trial.source_zero h.data).toCompactSource hcg hm)
    have ho : ((W^(2*m))⁻¹)^(1-1/2:ℝ) = (W^m)⁻¹ := by
      rw [inv_rpow (by positivity),← rpow_natCast W (2*m),← rpow_mul h₂.le,
        ← rpow_natCast W m]
      congr 2
      push_cast
      ring
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ two_pos,ho] at hd'
    exact hd'.trans (le_trans (le_of_eq (by rw [div_eq_mul_inv]; ring))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 2*A*Screen.bill Z ≤ D₀ from le_max_left ..) (by positivity)) (by positivity)))
  intro hx hB b htest h₀
  have hh : 27*9^3*Z ≤ D₀ := (le_add_of_nonneg_left zero_le_one).trans (le_max_right ..)
  exact (Screen.endpoint hw hZ n hx hB htest h₀ i).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward
end
