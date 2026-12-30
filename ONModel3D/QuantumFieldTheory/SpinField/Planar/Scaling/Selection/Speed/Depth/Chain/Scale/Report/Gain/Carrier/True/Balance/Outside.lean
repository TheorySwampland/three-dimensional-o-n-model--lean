module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single error for all bounded tests of the central tile. The test
may be chosen after both letters of the exchange are known. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Block (region)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem simultaneous (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {L n : ℕ} {P : Sensor A 0 L}, 16 ≤ n → P.Small n (domain n) δ →
      ∃ Z : Word A n × Ω → ℝ, (∃ B, Test Z B) ∧ (∀ p, 0 ≤ Z p) ∧
        (∫ p, Z p ∂words ((reader P).draw ν) n ⊗ₘ P.posterior ν n) ≤
          C * (1+(n:ℝ))^2 * Real.exp (-(c*n)) ∧
        ∀ (y : Word A n) (σ : Ω) (f : Ω → ℝ), Test f 1 →
          DependsOn f (region 0 L (box 0) : Set Site) →
          |(∫ ξ, f ξ ∂(resample P y (domain n) σ).toMeasure) -
            ∫ ξ, f ξ ∂P.posterior ν n y| ≤ Z (y,σ) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := Carrier.near hν
  refine ⟨δ,2*C,c,hδ,by linarith only [hC],hc,?_⟩
  intro A _ _ _ L n P hn hs
  let ρ := words ((reader P).draw ν) n
  let μ := ρ ⊗ₘ P.posterior ν n
  obtain ⟨Z,⟨B,hB⟩,hZ,hmean,hpair⟩ := h (m := 0) (Tier.records_draw P ν n) hn hs
  have hZy (y : Word A n) : Test (fun σ => Z (y,σ)) B := hB.comp measurable_prodMk_left
  let M (y : Word A n) := ∫ τ, Z (y,τ) ∂P.posterior ν n y
  have hM : Test (fun p : Word A n × Ω => M p.1) B := by
    refine ⟨(measurable_of_finite M).comp measurable_fst,fun p => ?_⟩
    have he := norm_integral_le_of_norm_le_const (μ := P.posterior ν n p.1)
      (f := fun τ => Z (p.1,τ)) (C := B)
      (ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le ((hZy p.1).2 τ))
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using he
  refine ⟨fun p => Z p + M p.1,⟨B+B,hB.1.add hM.1,fun p =>
    (abs_add_le _ _).trans (add_le_add (hB.2 p) (hM.2 p))⟩,
    fun p => add_nonneg (hZ p) (integral_nonneg fun _ => hZ _),?_,?_⟩
  · have he : (∫ p, M p.1 ∂μ) = ∫ p, Z p ∂μ := by
      rw [Measure.integral_compProd (hM.integrable μ),Measure.integral_compProd (hB.integrable _)]
      refine integral_congr_ae (ae_of_all _ fun _ => ?_)
      simp only [integral_const,probReal_univ,one_smul]
      rfl
    rw [integral_add (hB.integrable μ) (hM.integrable μ),he]
    simp only [Nat.cast_zero,sub_zero] at hmean
    refine (add_le_add hmean hmean).trans_eq ?_
    ring
  · intro y σ f hf hl
    let a := fun τ => ∫ ξ, f ξ ∂(resample P y (domain n) τ).toMeasure
    have ha : Test a 1 := resample_test hf
    have hstay : (∫ τ, a τ ∂P.posterior ν n y) = ∫ τ, f τ ∂P.posterior ν n y :=
      Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
        (free_isGibbs hν) _ hf
    have hi := (hZy y).integrable (P.posterior ν n y)
    have he : a σ - (∫ τ, f τ ∂P.posterior ν n y) =
        ∫ τ, (a σ - a τ) ∂P.posterior ν n y := by
      rw [integral_sub (integrable_const _) (ha.integrable _),hstay,integral_const,
        probReal_univ,one_smul]
    change |a σ - _| ≤ _
    rw [he]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (((integrable_const _).sub (ha.integrable _)).abs)
      ((integrable_const (Z (y,σ))).add hi) fun τ => hpair y σ τ f hf hl).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
