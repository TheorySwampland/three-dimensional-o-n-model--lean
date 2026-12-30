module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Strength

/-! A weighted maximum over the observation center and every lattice width in a fixed interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

def margin (T : ℕ) (z : Site) := (T:ℝ) - ‖z‖

def score (F : Site → ℕ → ℝ) (T : ℕ) (z : Site) (R : ℕ) :=
  (margin T z / R)^(95/32:ℝ) * F z R

structure Best (F : Site → ℕ → ℝ) (n T : ℕ) (z : Site) (R : ℕ) : Prop where
  center : z ∈ box T
  low : n ≤ R
  high : R ≤ T
  maximal : ∀ y ∈ box T, ∀ s, n ≤ s → s ≤ T → score F T y s ≤ score F T z R

variable {F : Site → ℕ → ℝ}

theorem best (F : Site → ℕ → ℝ) (hn : n ≤ T) : ∃ z R, Best F n T z R := by
  let A := box T ×ˢ Finset.Icc n T
  have hs : A.Nonempty := ⟨(0,n),Finset.mem_product.mpr
    ⟨mem_box_norm.mpr (by rw [norm_zero]; positivity),Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩⟩
  obtain ⟨p,hp,h⟩ := Finset.exists_max_image A (fun a => score F T a.1 a.2) hs
  obtain ⟨hz,hR⟩ := Finset.mem_product.mp hp
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hR
  exact ⟨p.1,p.2,hz,hl,hu,fun y hy s hs hs' =>
    h (y,s) (Finset.mem_product.mpr ⟨hy,Finset.mem_Icc.mpr ⟨hs,hs'⟩⟩)⟩

namespace Best

variable (h : Best F n T z R)
include h

theorem nonneg : 0 ≤ margin T z := sub_nonneg.mpr (mem_box_norm.mp h.center)

theorem origin (hl : n ≤ r) (hu : r ≤ T) :
    ((T:ℝ)/r)^(95/32:ℝ) * F 0 r ≤ score F T z R := by
  simpa only [score,margin,norm_zero,sub_zero] using h.maximal 0
    (mem_box_norm.mpr (by rw [norm_zero]; positivity)) r hl hu

theorem room (hR : 0 < R) (hC : 0 ≤ C) (hc : F z R ≤ C)
    (hh : (2*(J:ℝ))^(95/32:ℝ) * C < score F T z R) :
    2 * (J:ℝ) * R < margin T z := by
  by_contra! hsmall
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have h₀ := div_nonneg h.nonneg hr.le
  have h₁ := Real.rpow_le_rpow h₀ ((div_le_iff₀ hr).mpr hsmall)
    (by norm_num : (0:ℝ) ≤ 95/32)
  exact hh.not_ge ((mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg h₀ _)).trans
    (mul_le_mul_of_nonneg_right h₁ hC))

theorem compare (hn : 0 < n) (hN : 0 ≤ F z R) (hy : y ∈ box T)
    (hl : n ≤ r) (hu : r ≤ T) (hp : 0 < margin T y) (hD : 0 ≤ D)
    (hm : margin T z ≤ D * margin T y) :
    F y r ≤ F z R * (D * ((r:ℝ)/R))^(95/32:ℝ) := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (hn.trans_le hl)
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hn.trans_le h.low)
  have h₀ : margin T z / R ≤ margin T y / r * (D * ((r:ℝ)/R)) := by
    refine (div_le_div_of_nonneg_right hm hR.le).trans_eq ?_
    field_simp
  have h₁ := Real.rpow_le_rpow (div_nonneg h.nonneg hR.le) h₀
    (by norm_num : (0:ℝ) ≤ 95/32)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h₁
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (div_pos hp hr) (95/32:ℝ))
  exact (h.maximal y hy r hl hu).trans ((mul_le_mul_of_nonneg_right h₁ hN).trans_eq (by ring))

end Best

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
