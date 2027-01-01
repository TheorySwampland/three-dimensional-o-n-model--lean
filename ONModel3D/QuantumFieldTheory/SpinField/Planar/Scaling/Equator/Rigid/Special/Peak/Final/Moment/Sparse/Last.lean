module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source concentration estimate gives the last prediction price after removing a common centered ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}

variable {L T₀ : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K)

open Asymmetric (vacuum)
open Transport (Last Wall terminal power)
variable {i : Fin 3} {c : Point 2} {J : Site → ℝ}


variable {j E : ℝ} {ν : Construction.Mesh.Grid.Law}

theorem last (h : Kernel.Remote.Target F.ν B j K C)
    (hρ : F.ρ ∈ Ioc (0:ℝ) (1/10^10)) (ht : K ≤ exp F.t)
    (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (hA : 1 ≤ A)
    (he : ∀ y, f y ≤ A*(depth (y-c))^(-(17/4:ℝ)))
    (hr : K*A^C ≤ R) (hc : 10^4*R ≤ depth c) (hR : 1 ≤ R) (hK : 1 ≤ K) :
    Last F f R (K*A^C*R^(-1-j)) := by
  intro X hx hs hz
  have hp := zero_lt_one.trans_le hR
  have ha := zero_lt_one.trans_le hA
  have hk := zero_lt_one.trans_le hK
  have hb := hf.blank F R 0
  have hh := Frame.blank_le hf.nonneg F R 0
  have h₀ (y) (hy : ‖y‖ ≤ R) : F.blank R 0 f y = 0 := by
    rw [Frame.blank,Pi.sub_apply,Frame.removed,position_zero,sub_zero,
      cut_one hp hy,mul_one,sub_self]
  have hy := h F rfl hρ ht _ hb A hA c (fun y => (hh y).trans (he y)) _ hr hc h₀ X hx hs hz
  have hm := zero_lt_one.trans_le (Frame.mass_one hν hρ.1 hf.toCompactSource hf.nonneg)
  rw [Transport.masked hρ.1 hf,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  exact hy.trans (mul_le_mul_of_nonneg_left
    (Frame.mass_mono hν hρ.1 hb.toCompactSource hf.toCompactSource hb.nonneg hh)
    (mul_nonneg (by positivity) (prediction_nonneg ..)))

def thin (A R : ℝ) := A * R^(-(17/4:ℝ))

theorem far (hc : 10^4*R ≤ depth c) (hR : 1 ≤ R)
    {y : Point 2} (hy : ‖y‖ ≤ 8*R) : R ≤ depth (y-c) := by
  have he := norm_sub_norm_le c y
  rw [norm_sub_rev] at he
  unfold depth at hc ⊢
  linarith only [he,hc,hy,hR]

theorem small_dose (hR : 1 ≤ R) (hA : 1 ≤ A) (hr : 8^3*A ≤ R) :
    thin A R ∈ Ioc (0:ℝ) 1 ∧ thin A R*(8*R)^3 ≤ 1 := by
  have hp := zero_lt_one.trans_le hR
  have ha := zero_lt_one.trans_le hA
  have hd : 0 < thin A R := by unfold thin; positivity
  have he : thin A R*(8*R)^3 ≤ 1 := by
    rw [thin,mul_pow,show A*R^(-(17/4:ℝ))*(8^3*R^3) =
      8^3*A*(R^(-(17/4:ℝ))*R^3) by ring,← rpow_natCast R 3,← rpow_add hp]
    refine le_trans (mul_le_mul hr
      (rpow_le_rpow_of_exponent_le hR (by norm_num : -(17/4:ℝ)+↑(3:ℕ) ≤ -1))
      (by positivity) hp.le) ?_
    rw [rpow_neg_one,mul_inv_cancel₀ hp.ne']
  exact ⟨⟨hd,(le_mul_of_one_le_right hd.le
    (one_le_pow₀ (by linarith only [hR] : 1 ≤ 8*R))).trans he⟩,he⟩

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
