module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Given the letters of a box, additional knowledge of all spins outside
the box changes the prediction of the central spins by an exponentially
small amount in the mean. Any further report from outside has the same
bound, since it is covered by an average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Carrier (resample resample_test)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Block (region)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem outside (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L m n : ℕ} {P : Sensor A o L} {ρ : Measure (Word A n)} [IsProbabilityMeasure ρ],
      P.Records ν ρ → m+16 ≤ n → P.Small n (domain n) δ →
      ∀ f : Word A n → Ω → ℝ, (∀ y, Test (f y) 1) →
        (∀ y, DependsOn (f y) (region o L (box m) : Set Site)) →
        (∫ p : Word A n × Ω, |(∫ ξ, f p.1 ξ ∂(resample P p.1 (domain n) p.2).toMeasure) -
          ∫ τ, f p.1 τ ∂P.posterior ν n p.1| ∂ρ ⊗ₘ P.posterior ν n) ≤
            C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Carrier.near hν
  refine ⟨δ,2*C,c,hδ,by linarith only [hC],hc,?_⟩
  intro A _ _ _ o L m n P ρ _ hr hn hs f hf hl
  obtain ⟨Z,⟨B,hB⟩,hZ,hmean,hpair⟩ := h hr hn hs
  let μ := ρ ⊗ₘ P.posterior ν n
  have hZy (y : Word A n) : Test (fun σ => Z (y,σ)) B := hB.comp measurable_prodMk_left
  let a (y : Word A n) (σ : Ω) := ∫ ξ, f y ξ ∂(resample P y (domain n) σ).toMeasure
  have ha (y : Word A n) : Test (a y) 1 := resample_test (hf y)
  have hstay (y : Word A n) : (∫ τ, a y τ ∂P.posterior ν n y) = ∫ τ, f y τ ∂P.posterior ν n y :=
    Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
      (free_isGibbs hν) _ (hf y)
  have hpoint (p : Word A n × Ω) : |a p.1 p.2 - ∫ τ, f p.1 τ ∂P.posterior ν n p.1| ≤
      Z p + ∫ τ, Z (p.1,τ) ∂P.posterior ν n p.1 := by
    have hi : Integrable (fun τ => Z (p.1,τ)) (P.posterior ν n p.1) := (hZy p.1).integrable _
    have he : a p.1 p.2 - ∫ τ, f p.1 τ ∂P.posterior ν n p.1 =
        ∫ τ, (a p.1 p.2 - a p.1 τ) ∂P.posterior ν n p.1 := by
      rw [integral_sub (integrable_const _) ((ha p.1).integrable _),hstay,integral_const,
        probReal_univ,one_smul]
    rw [he]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (((integrable_const _).sub ((ha p.1).integrable _)).abs)
      ((integrable_const (Z p)).add hi) fun τ => hpair p.1 p.2 τ (f p.1) (hf p.1) (hl p.1)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  let M (y : Word A n) := ∫ τ, Z (y,τ) ∂P.posterior ν n y
  have hM : Integrable (fun p : Word A n × Ω => M p.1) μ := by
    refine Integrable.of_bound ((measurable_of_finite M).comp measurable_fst).aestronglyMeasurable B
      (ae_of_all _ fun p => ?_)
    have := norm_integral_le_of_norm_le_const (μ := P.posterior ν n p.1)
      (f := fun τ => Z (p.1,τ)) (C := B)
      (ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le ((hZy p.1).2 τ))
    simpa only [probReal_univ,mul_one] using this
  have hMean : (∫ p, M p.1 ∂μ) = ∫ p, Z p ∂μ := by
    rw [Measure.integral_compProd hM,Measure.integral_compProd (hB.integrable _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [integral_const,probReal_univ,one_smul]
    rfl
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) ((hB.integrable μ).add hM)
    (ae_of_all _ hpoint)).trans ?_
  have hadd : (∫ p, (Z + fun p : Word A n × Ω => M p.1) p ∂μ) = 2 * ∫ p, Z p ∂μ := by
    simp only [Pi.add_apply]
    rw [integral_add (hB.integrable μ) hM,hMean]
    ring
  refine hadd.le.trans ?_
  have := mul_le_mul_of_nonneg_left hmean zero_le_two
  linarith only [this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
