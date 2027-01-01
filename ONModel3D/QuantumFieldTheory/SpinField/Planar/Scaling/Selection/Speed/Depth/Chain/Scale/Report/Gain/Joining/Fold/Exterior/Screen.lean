module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Outer
import Mathlib.Tactic.Linarith

/-! Separation of hidden spins across a band with a possibly uninformative central report. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Carrier (resample resample_test resample_fixed)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Block (region)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem screen (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L m n : ℕ} {P : Sensor A o L} {ρ : Measure (Word A n)} [IsProbabilityMeasure ρ],
      P.Records ν ρ → m+16 ≤ n → P.Small n (domain n \ box m) δ →
      ∀ f g : Word A n → Ω → ℝ, (∀ y, Test (f y) 1) →
        (∀ y, DependsOn (f y) (region o L (box m) : Set Site)) → (∀ y, Test (g y) 1) →
        (∀ y, DependsOn (g y) (region o L (domain n) : Set Site)ᶜ) →
        |∫ p : Word A n × Ω, (f p.1 p.2 - ∫ τ, f p.1 τ ∂P.posterior ν n p.1) * g p.1 p.2
          ∂ρ ⊗ₘ P.posterior ν n| ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Exterior.outside hν
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ o L m n P ρ _ hr hn hs f g hf hl hg ho
  refine le_trans ?_ (h hr hn hs f hf hl)
  let e (y : Word A n) : ℝ := ∫ τ, f y τ ∂P.posterior ν n y
  let a (y : Word A n) (σ : Ω) := ∫ ξ, f y ξ ∂(resample P y (domain n) σ).toMeasure
  have ha (y : Word A n) : Test (a y) 1 := resample_test (hf y)
  have he (y : Word A n) : |e y| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P.posterior ν n y) (f := f y) (C := 1)
      (ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le ((hf y).2 τ))
    simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using this
  have hprod {u v : Word A n → Ω → ℝ} (hu : ∀ y, Test (u y) 1) (hv : ∀ y, Test (v y) 1) :
      Integrable (fun p : Word A n × Ω => (u p.1 p.2 - e p.1) * v p.1 p.2)
        (ρ ⊗ₘ P.posterior ν n) := by
    refine Integrable.of_bound (measurable_from_prod_countable_right fun y =>
      show Measurable fun σ => (u y σ - e y) * v y σ from
        ((hu y).1.sub measurable_const).mul (hv y).1).aestronglyMeasurable 2 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    have h₁ := (abs_sub (u p.1 p.2) (e p.1)).trans (add_le_add ((hu p.1).2 p.2) (he p.1))
    rw [one_add_one_eq_two] at h₁
    exact (mul_le_mul h₁ ((hv p.1).2 p.2) (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
  have hswap : (∫ p : Word A n × Ω, (f p.1 p.2 - e p.1) * g p.1 p.2 ∂ρ ⊗ₘ P.posterior ν n) =
      ∫ p : Word A n × Ω, (a p.1 p.2 - e p.1) * g p.1 p.2 ∂ρ ⊗ₘ P.posterior ν n := by
    rw [Measure.integral_compProd (hprod hf hg),Measure.integral_compProd (hprod ha hg)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hi {u : Ω → ℝ} (hu : Test u 1) : Integrable (fun σ => u σ * g y σ) (P.posterior ν n y) :=
      (hu.integrable _).mul_bdd (hg y).1.aestronglyMeasurable
        (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le ((hg y).2 σ))
    have hgi : Integrable (fun σ => e y * g y σ) (P.posterior ν n y) :=
      ((hg y).integrable _).const_mul _
    have hT : Test (fun σ => f y σ * g y σ) 1 := by
      refine ⟨(hf y).1.mul (hg y).1,fun σ => ?_⟩
      rw [abs_mul]
      exact (mul_le_mul ((hf y).2 σ) ((hg y).2 σ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hs := Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
      (free_isGibbs hν) (region o L (domain n)) hT
    have hin (σ : Ω) : (∫ ξ, f y ξ * g y ξ ∂(resample P y (domain n) σ).toMeasure) =
        a y σ * g y σ := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [resample_fixed (P := P) (y := y) (V := domain n) (σ := σ)] with ξ hξ
      have : g y ξ = g y σ := ho y fun x hx => hξ x fun hi => hx (Block.mem_region.mpr hi)
      simp only [this]
    simp only [sub_mul]
    rw [integral_sub (hi (hf y)) hgi,integral_sub (hi (ha y)) hgi]
    refine congrArg (· - _) (hs.symm.trans (integral_congr_ae (ae_of_all _ hin)))
  change |∫ p : Word A n × Ω, (f p.1 p.2 - e p.1) * g p.1 p.2 ∂ρ ⊗ₘ P.posterior ν n| ≤ _
  rw [hswap]
  refine abs_integral_le_integral_abs.trans (integral_mono (hprod ha hg).abs ?_ fun p => ?_)
  · have h₁ := (hprod ha (v := fun _ _ => 1) fun _ => ⟨measurable_const,fun _ => abs_one.le⟩).abs
    simpa only [mul_one] using h₁
  · change |(a p.1 p.2 - e p.1) * g p.1 p.2| ≤ |a p.1 p.2 - e p.1|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((hg p.1).2 p.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
