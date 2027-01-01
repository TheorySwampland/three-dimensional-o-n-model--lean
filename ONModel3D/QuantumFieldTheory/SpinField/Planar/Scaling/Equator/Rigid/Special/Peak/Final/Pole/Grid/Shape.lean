module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Gain
import Mathlib.Tactic.Linarith

/-! Use the first curvature jet relative to the unperturbed flat profile. -/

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

variable {X : Observable}


def Shape (ν : ProbabilityMeasure (SpinConfiguration 2)) (t A C : ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) 1, 1-gain ν t (1+y) ∈ Icc 0 (C*y) ∧
    |1-gain ν t (1+y)-A*y| ≤ C*y^2

theorem shapes (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C ≥ (1:ℝ), ∀ t, (∀ l ∈ Icc 0 (log 2), Steady ν (t+l)) →
      ∃ A, Shape ν t A C := by
  obtain ⟨D,hD,h⟩ := gain_taylor hν
  refine ⟨3*D,by linarith only [hD],fun t ht => ?_⟩
  obtain ⟨α,β,hα,hβ,hg⟩ := h t
  refine ⟨-α,fun y hy => ?_⟩
  have hge : gain ν t (1+y) ≤ 1 := by
    conv_rhs => rw [← gain_one ν t]
    have hm := gain_anti hν ht
    rw [exp_log two_pos] at hm
    exact hm ⟨le_rfl,one_le_two⟩ ⟨le_add_of_nonneg_right hy.1,
      by linarith only [hy.2]⟩ (le_add_of_nonneg_right hy.1)
  have h₀ := zero_le_one.trans hD
  have h₁ : |α*y| ≤ D*y := by rw [abs_mul,abs_of_nonneg hy.1]; exact mul_le_mul_of_nonneg_right hα hy.1
  have h₂ : |β*y^2| ≤ D*y^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
  have h₃ : D*y^3 ≤ D*y^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hy.1 hy.2 (by decide)) h₀
  have h₄ : D*y^2 ≤ D*y := mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right hy.1 hy.2) h₀
  have hu := abs_le.mp (hg y hy)
  have hv := abs_le.mp h₂
  refine ⟨⟨sub_nonneg.mpr hge,by linarith only [hu.1,hv.1,(abs_le.mp h₁).1,h₃,h₄]⟩,?_⟩
  have h₅ := mul_nonneg h₀ (sq_nonneg y)
  exact abs_le.mpr ⟨by linarith only [hu.2,hv.2,h₃,h₅],by linarith only [hu.1,hv.1,h₃,h₅]⟩

open QFTInfra.Foundation (radius)

def jet (t A : ℝ) (q : Site → ℝ) (i : Site) := A*(radius (loc t i)^2/4)*q i

theorem Local.jet (h : Local a) (t A : ℝ) : Local (Grid.jet t A a) := by
  obtain ⟨Λ,hΛ⟩ := h
  exact ⟨Λ,fun i hi => by rw [Grid.jet,hΛ _ hi,mul_zero]⟩

theorem curved_eq (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) {s R : ℝ}
    (hs : 0 ≤ s) (hR : 0 < R) (i : Site) :
    coeff ν t (front hν t hs hR) i =
      gain ν t (1+s*(radius (loc t i)^2/4)) * coeff ν t (front hν t le_rfl hR) i := by
  rw [coeff,coeff,front_apply,front_apply,Equator.Quiet.Profile.chord,Equator.Quiet.Profile.chord,zero_mul,zero_div,add_zero,gain_one,
    one_mul,mul_div_assoc,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
