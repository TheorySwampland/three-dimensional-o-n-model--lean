module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Ring

/-! Predict a bounded magnetic wall field from a finite report. Centering and the bound hold even on zero mass reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}


def forecast (ν : ProbabilityMeasure Ω) (Y : I → Observable) (G : Observable) (i : I) : ℝ :=
  (∫ σ, Y i σ * G σ ∂ν.toMeasure) / (∫ σ, Y i σ ∂ν.toMeasure)

variable (ν) (hy : ∀ i, Test (Y i) 1) (hn : ∀ i σ, 0 ≤ Y i σ) (hg : Test G C)
include hy hn hg

theorem numerator (i : I) :
    |∫ σ, Y i σ * G σ ∂ν.toMeasure| ≤ (∫ σ, Y i σ ∂ν.toMeasure) * C := by
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (((hy i).mul hg).integrable _).abs (((hy i).integrable _).mul_const C) ?_)
  intro σ
  change |Y i σ * G σ| ≤ _
  rw [abs_mul,abs_of_nonneg (hn i σ)]
  exact mul_le_mul_of_nonneg_left (hg.2 σ) (hn i σ)

theorem weighted (i : I) :
    (∫ σ, Y i σ ∂ν.toMeasure) * forecast ν Y G i = ∫ σ, Y i σ * G σ ∂ν.toMeasure := by
  unfold forecast
  by_cases h : (∫ σ, Y i σ ∂ν.toMeasure) = 0
  · have hh := numerator ν hy hn hg i
    rw [h,zero_mul] at hh ⊢
    exact (abs_nonpos_iff.mp hh).symm
  exact mul_div_cancel₀ _ h

theorem centered (i : I) :
    (∫ σ, Y i σ * (G σ - forecast ν Y G i) ∂ν.toMeasure) = 0 := by
  simp only [mul_sub]
  rw [integral_sub (((hy i).mul hg).integrable _) (((hy i).integrable _).mul_const _),
    integral_mul_const,weighted ν hy hn hg i,sub_self]

theorem forecast_bound (hc : 0 < C) (i : I) : |forecast ν Y G i| ≤ C := by
  unfold forecast
  have hh : 0 ≤ (∫ σ, Y i σ ∂ν.toMeasure) := integral_nonneg (hn i)
  rcases hh.eq_or_lt with h|h
  · rw [← h,div_zero,abs_zero]
    exact hc.le
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm]
  exact numerator ν hy hn hg i

def fluctuation (ν : ProbabilityMeasure Ω) (Y : I → Observable)
    (G : Observable) (C : ℝ) (i : I) : Observable :=
  fun σ => (G σ - forecast ν Y G i)/C

theorem fluctuation_test (hc : 0 < C) (i : I) :
    Test (fluctuation ν Y G C i) 2 := by
  refine ⟨(hg.1.sub measurable_const).div_const C,fun σ => ?_⟩
  rw [fluctuation,abs_div,abs_of_pos hc,div_le_iff₀ hc,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hg.2 σ) (forecast_bound ν hy hn hg hc i))

theorem fluctuation_zero (i : I) :
    (∫ σ, Y i σ * fluctuation ν Y G C i σ ∂ν.toMeasure) = 0 := by
  simp only [fluctuation,← mul_div_assoc,integral_div,centered ν hy hn hg i,zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
