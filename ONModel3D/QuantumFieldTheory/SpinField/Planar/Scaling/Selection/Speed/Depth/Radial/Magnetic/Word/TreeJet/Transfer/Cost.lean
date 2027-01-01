module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Evaluate the shell variation with one optimized wall test for each report and a centered interior readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory ProbabilityTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (coins coins_mass)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology Classical ProbabilityTheory

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {o : Site} {L m n : ℕ} (Q : Sensor A o L) (ν : ProbabilityMeasure Ω)

local notation "W" => Word A n
local notation "μ" => ν.toMeasure ⊗ₘ coins Q (box n)

def truncate (B x : ℝ) := max (-B) (min B x)

theorem truncate_test {B : ℝ} (hB : 0 ≤ B) : Test (truncate B) B := by
  refine ⟨measurable_const.max (measurable_const.min measurable_id),fun x => ?_⟩
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hB) (min_le_left _ _)⟩

theorem truncate_eq {B x : ℝ} (h : |x| ≤ B) : truncate B x = x := by
  rw [truncate,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem cost {X Z : W → Observable} (hx : ∀ y, Test (X y) 2) (hz : ∀ y, Test (Z y) 1)
    (he : ∀ y, (∫ σ, Q.weight y σ * X y σ ∂ν.toMeasure) = 0) :
    |∑ y, ∫ σ, Q.weight y σ * X y σ * Z y σ ∂ν.toMeasure| ≤
      8 * Stress.Fixed.Gap.Report.error (μ) (value X) (value Z) Prod.snd := by
  have hx' : Test (value X) 2 :=
    ⟨value_measurable (fun y => (hx y).1),fun p => (hx p.2).2 p.1⟩
  have hz' : Test (value Z) 1 :=
    ⟨value_measurable (fun y => (hz y).1),fun p => (hz p.2).2 p.1⟩
  have h₁ : Test (fun _ : ℝ => (1:ℝ)) 1 := ⟨measurable_const,fun _ => abs_one.le⟩
  obtain ⟨g,hg,h⟩ := Stress.Fixed.Gap.Report.extract («μ» := μ)
    hx'.1 hz'.1 measurable_snd (truncate_test zero_le_two) h₁
    (fun _ => zero_le_one) (truncate_test zero_le_one)
  simp only [truncate_eq (hx'.2 _),truncate_eq (hz'.2 _),one_mul,mul_one] at h
  erw [average Q ν (hx'.mul hz'),average Q ν (hx'.mul (hg.comp measurable_snd))] at h
  have hall (y : W) : (∫ σ, Q.weight y σ * (X y σ * g y) ∂ν.toMeasure) = 0 := by
    simp_rw [← mul_assoc]
    rw [integral_mul_const,he,zero_mul]
  simp only [Function.comp_apply,value,hall,Finset.sum_const_zero,zero_add] at h
  norm_num at h
  simpa only [mul_assoc] using h

open Chain.Scale.Report.Gain.Carrier (annular)

theorem separated (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {o : Site} {L m n : ℕ} (P : Sensor A o L),
        P.Small n (domain n \ box (m+3)) δ →
        ∀ (X Z : Word A n → Observable), (∀ y, Test (X y) 2) → (∀ y, Test (Z y) 1) →
        (∀ y, DependsOn (X y) (Block.region o L (box m) : Set Site)) →
        (∀ y, DependsOn (Z y) (Block.region o L (domain n) : Set Site)ᶜ) →
        (∀ y, (∫ σ, P.weight y σ * X y σ ∂ν.toMeasure) = 0) →
        |∑ y, ∫ σ, P.weight y σ * X y σ * Z y σ ∂ν.toMeasure| ≤
          8 * (C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m)))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,ha⟩ := annular hν Current.bounded_twist
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ o L m n P hp X Z hx hz hi he h
  exact (cost P ν hx hz h).trans (mul_le_mul_of_nonneg_left
    (ha (model P ν (fun y => (hx y).1) (fun y => (hz y).1) hi he)
      (value_measurable (fun y => (hx y).1)) (value_measurable (fun y => (hz y).1))
      measurable_snd hp) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
