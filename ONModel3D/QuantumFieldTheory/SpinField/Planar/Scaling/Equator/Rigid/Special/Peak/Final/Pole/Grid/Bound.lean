module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bound the centered raw response at every positive curvature on a sufficiently fine mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {R s : ℝ}
open QFTInfra.Foundation (radius)
open Equator.Quiet.Sphere.Probe (transverse mean)


def raw (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hR : 0 < R) (s : ℝ) :=
  if hs : 0 < s then center ν t (coeff ν t (front hν t hs.le hR)) else 0

theorem bounded (hν : IsFreeBoundaryState betaChi ν) :
    ∃ U > (0:ℝ), ∃ N : ℕ, ∀ t, N ≤ Equator.Quiet.Profile.width t →
      ∀ {R : ℝ} (hR : 0 < R) (s : ℝ), |raw hν t hR s| ≤ U := by
  obtain ⟨C,hC,h⟩ := gain_bounds hν
  have hp := zero_le_one.trans hC
  obtain ⟨U,hU,N,hu⟩ := upper hν hp
  refine ⟨U,hU,N,fun t ht R hR s => ?_⟩
  unfold raw
  split
  · next hs =>
    have hw := front_window hν hs.le hR t
    have hl := compact hw.1 ν t
    have h₀ := coeff_nonneg hw ν t
    rw [abs_of_nonneg (show 0 ≤ center ν t (coeff ν t (front hν t hs.le hR)) from
      div_nonneg (nonneg hν hl h₀ _) (amp_pos ..).le)]
    refine hu _ ht _ hl h₀ (fun i => ?_) 0
    apply mul_le_mul_of_nonneg_left _ (scale_pos ..).le
    exact (front_le hν hs.le hR t _).trans ((h t _ (chord_ge hs.le _)).2.trans
      (mul_le_of_le_one_right hp (inv_le_one_of_one_le₀ (one_le_pow₀ (chord_ge hs.le _)))))
  rw [abs_zero]
  exact hU.le

theorem floor_window {x : ℝ} (hx : 0 ≤ x) :
    (2:ℝ)^⌊x⌋₊ ≤ exp x ∧ (1/2:ℝ)^(80*⌊x⌋₊+160) ≤ exp (-x) := by
  have hlo : 1/2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
    rw [log_inv] at he
    linarith only [he]
  have hhi : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos two_pos]
  have hn : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [← log_le_iff_le_exp (by positivity),log_pow]
    exact (mul_le_of_le_one_right hn hhi).trans (Nat.floor_le hx)
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hlo hn,hlo,Nat.lt_floor_add_one x,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
