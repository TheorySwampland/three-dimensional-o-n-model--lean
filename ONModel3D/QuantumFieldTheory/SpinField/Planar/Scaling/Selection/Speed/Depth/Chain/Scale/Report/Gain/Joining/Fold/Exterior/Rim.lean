module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Belt.Rooted
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sample estimate is used only at vertices reachable by a short exploration from the rim. All other probe errors are set to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain rim depth guard rate rate_pos prefactor prefactor_pos long)
open Recovery.Letter (Sensor Word)
open Block (region)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem near (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L m n : ℕ} {P : Sensor A o L} {ρ : Measure (Word A n)} [IsProbabilityMeasure ρ],
      P.Records ν ρ → m+16 ≤ n → P.Small n (domain n \ box m) δ →
      ∃ Z : Word A n × Ω → ℝ, (∃ B, Test Z B) ∧ (∀ p, 0 ≤ Z p) ∧
        (∫ p, Z p ∂ρ ⊗ₘ P.posterior ν n) ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) ∧
        ∀ (y : Word A n) (σ τ : Ω) (f : Ω → ℝ), Test f 1 →
          DependsOn f (region o L (box m) : Set Site) →
          |(∫ ξ, f ξ ∂(resample P y (domain n) σ).toMeasure) -
            ∫ ξ, f ξ ∂(resample P y (domain n) τ).toMeasure| ≤ Z (y,σ) + Z (y,τ) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  obtain ⟨δ,hδ,hp⟩ := Sensor.product hν Current.bounded_twist hε
  refine ⟨δ,prefactor C,rate,hδ,prefactor_pos hC,rate_pos,?_⟩
  intro A _ _ _ o L m n P ρ _ hr hn hs
  let U := domain n
  let V := domain n \ box m
  let O := rim n
  let k := depth m n
  let μ := ρ ⊗ₘ P.posterior ν n
  let r (i : Site) (p : Word A n × Ω) : ℝ := if i ∈ V then P.localError i p.1 p.2 else 0
  have hrm (i : Site) : Measurable (r i) := by
    by_cases hi : i ∈ V
    · have h := P.measurable_score n V i
      simp only [P.world_score hi] at h
      simpa only [r,ite_eq_left hi] using h
    · simpa only [r,ite_eq_right hi] using measurable_const
  have hsamp : Samples μ r ε := by
    refine ⟨hrm,fun i p => ?_,fun S hS => ?_⟩
    · unfold r
      split
      · exact P.localError_mem ..
      · exact ⟨le_rfl,zero_le_one⟩
    · by_cases hsub : S ⊆ V
      · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) (hp hr hs S hsub hS)
        exact Finset.prod_congr rfl fun i hi =>
          (ite_eq_left (hsub hi)).trans (congrFun (P.world_score (hsub hi) p.1) p.2).symm
      · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hsub
        have he (p : Word A n × Ω) : ∏ j ∈ S, r j p = 0 :=
          Finset.prod_eq_zero hi (ite_eq_right hi')
        simp only [he,integral_zero]
        exact pow_nonneg hε.le _
  obtain ⟨W,⟨B,hB⟩,hW,hmean,hpay⟩ := hc hsamp O k
  have hWy (y : Word A n) : Test (fun σ => W (y,σ)) B := hB.comp measurable_prodMk_left
  let M (p : Word A n × Ω) := ∫ τ, W (p.1,τ) ∂(resample P p.1 U p.2).toMeasure
  have hM : Test M B :=
    ⟨measurable_from_prod_countable_right fun y => (resample_test (hWy y)).1,
      fun p => (resample_test (hWy p.1)).2 p.2⟩
  have hstay : (∫ p, M p ∂μ) = ∫ p, W p ∂μ := by
    rw [Measure.integral_compProd (hM.integrable _),Measure.integral_compProd (hB.integrable _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
      (free_isGibbs hν) _ (hWy y)
  let e := Real.exp (-(decay*k))
  have he : 0 ≤ e := (Real.exp_pos _).le
  let a := O.card * Real.exp charge
  have ha : 0 ≤ a := by positivity
  have hM₀ (p : Word A n × Ω) : 0 ≤ M p := integral_nonneg fun τ => hW _
  refine ⟨fun p => e * (a + 2 * M p),⟨e * (a + 2 * B),?_⟩,?_,?_,?_⟩
  · refine ⟨(measurable_const.add (hM.1.const_mul 2)).const_mul _,fun p => ?_⟩
    rw [abs_of_nonneg (by have := hM₀ p; positivity)]
    have := (le_abs_self _).trans (hM.2 p)
    exact mul_le_mul_of_nonneg_left (by linarith only [this]) he
  · intro p
    have := hM₀ p
    positivity
  · have hq : (∫ p, e * (a + 2 * M p) ∂μ) = e * (a + 2 * ∫ p, W p ∂μ) := by
      have h₁ : (∫ p, 2 * M p ∂μ) = 2 * ∫ p, W p ∂μ := by rw [integral_const_mul,hstay]
      have h₂ : (∫ _, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
      rw [integral_const_mul,integral_add (integrable_const a) ((hM.integrable μ).const_mul 2),h₁,h₂]
    refine hq.trans_le ((mul_le_mul_of_nonneg_left ?_ he).trans (long hC hn))
    linarith only [hmean]
  · intro y σ τ f hf hl
    have heq {q S} (hq : q ∈ O) (hS : (S : Finset Site).card ≤ k)
        (hr' : Animal.Rooted q S) (z : Ω) :
        (∑ i ∈ S, if i ∈ domain n then P.localError i y z else 0) = ∑ i ∈ S, r i (y,z) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hd := Network.Eliminate.Origin.Match.rooted_distance hr' i hi
      have hi' : i ∉ box m := fun hmem =>
        (not_le.mpr ((guard hn).distant i hmem q hq)) (by
          have hcard : (S.card : ℝ) ≤ (depth m n : ℝ) := Nat.cast_le.mpr hS
          linarith only [hd,hcard])
      simp only [r,V,Finset.mem_sdiff,hi',not_false_eq_true,and_true]
    have h := resample_near (P := P) (y := y) (guard hn) (hWy y) (fun z => hW _)
      (fun q hq S hS hr' z => by rw [heq hq hS hr' z]; exact hpay q hq S hS hr' (y,z)) hf hl σ τ
    refine h.trans_eq ?_
    unfold e a M
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
