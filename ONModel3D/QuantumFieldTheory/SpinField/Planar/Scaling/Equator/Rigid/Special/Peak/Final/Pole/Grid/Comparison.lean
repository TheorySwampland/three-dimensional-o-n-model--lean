module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Grid
import Mathlib.Tactic.Ring

/-! The smooth magnetic unit absorbs the full susceptibility prefactor uniformly over time. -/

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

open Critical (slidingConstant slidingConstant_pos)
open NonGaussian.Threshold (boxDensity)

def Comparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) :=
  ∀ (t : ℝ) {a b : Site → ℝ} {D : ℝ}, Local a → Local b → 0 ≤ a → 0 ≤ b → 0 ≤ D →
    (∀ i, |a i - b i| ≤ scale ν t * D * decay (width t) i) →
      |center ν t a - center ν t b| ≤ C*D

theorem comparison (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), Comparison ν C := by
  obtain ⟨_,U,_,hU,h⟩ := density_bounds hν
  refine ⟨16*slidingConstant*U,mul_pos (mul_pos (by norm_num) slidingConstant_pos) hU,?_⟩
  intro t a b D ha hb h₁ h₂ hd hx
  have hp := amp_pos ν t
  have he := summed hν (width_pos t) ha hb h₁ h₂ (mul_nonneg (scale_pos ν t).le hd) hx
  rw [center,center,← sub_div,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right he hp.le).trans ?_
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h t).2
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) slidingConstant_pos.le)) hd
  rw [boxDensity] at hm
  rw [scale]
  exact le_trans (le_of_eq (by ring)) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
