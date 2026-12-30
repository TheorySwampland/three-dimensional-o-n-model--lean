module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One reserve for all pairs of samples of a finite volume which agree
on the known cells. The state only enters by its Gibbs property near the
center and by the product bound for separated local errors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Carrier
open LayerBridge.Surface (InRegion)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain rim depth guard rate rate_pos prefactor prefactor_pos long)
open Recovery.Letter (Sensor Word)
open Block (region index center width)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- Products of local errors at separated cells of U are small. -/
@[expose] def Rare {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {o : Site} {L N : ℕ} (P : Sensor A o L) (ν : ProbabilityMeasure Ω) (ρ : Measure (Word A N))
    (U : Finset Site) (ε : ℝ) : Prop :=
  ∀ S : Finset Site, S ⊆ U → (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
    (∫ p, ∏ v ∈ S, (P.world U p.1).score v p.2 ∂ρ ⊗ₘ P.posterior ν N) ≤ ε^S.card

theorem rare_volume (ht : Current.BoundedTwist) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L N : ℕ} {P : Sensor A o L} {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ]
      {U Λ : Finset Site}, P.Records (freeVolume Λ) ρ → P.Small N U δ →
      (∀ v ∈ U, move (center o L v) (box (4 * (5 * width L))) ⊆ Λ) →
      Rare P (freeVolume Λ) ρ U ε := by
  obtain ⟨C,hC,h⟩ := volume_comparison ht
  refine ⟨ε/C,by positivity,?_⟩
  intro A _ _ _ o L N P ρ _ U Λ hr hl hΛ S hU hs
  rw [P.product_eq hr hU hs]
  have hb (v) (_ : v ∈ S) : IsBoundedObservable (P.average N v) :=
    ⟨(P.average_test N v).1,1,(P.average_test N v).2⟩
  have hd (v) (_ : v ∈ S) : DependsOn (P.average N v)
      (move (center o L v) (box (5 * width L)) : Set Site) := by
    have he : 4 * width L + L ≤ 5 * width L := by unfold width; omega
    exact (P.average_support N v).mono
      (Finset.coe_subset.mpr (Finset.map_subset_map.mpr (Critical.Cut.box_subset he)))
  refine (h Λ L o S hs (fun v hv => hΛ v (hU hv)) (P.average N) hb hd).trans ?_
  refine le_trans ?_ (Finset.prod_const (s := S) ε).le
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) fun v hv => ?_
  simp_rw [abs_of_nonneg (P.average_nonneg N v _)]
  exact (mul_le_mul_of_nonneg_left (hl v (hU hv)) hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')

theorem reserve : ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
    ∀ {ν : ProbabilityMeasure Ω} {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {o : Site} {L N : ℕ} {P : Sensor A o L}
      {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ] {v : Site} {m n : ℕ}, m+16 ≤ n →
      InRegion betaChi (region o L (move v (domain n))) ν →
      Rare P ν ρ (move v (domain n)) ε → ∀ T : Finset Site, move v (box m) ⊆ T →
      ∃ Z : Word A N × Ω → ℝ, (∃ B, Test Z B) ∧ (∀ p, 0 ≤ Z p) ∧
        (∫ p, Z p ∂ρ ⊗ₘ P.posterior ν N) ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) ∧
        ∀ (y : Word A N) (σ τ : Ω), (∀ i, index o L i ∈ move v (domain n) → index o L i ∉ T →
          τ i = σ i) → ∀ f : Ω → ℝ, Test f 1 →
          DependsOn f (region o L (move v (box m)) : Set Site) →
          |(∫ ξ, f ξ ∂(resample P y (move v (domain n) ∩ T) σ).toMeasure) -
            ∫ ξ, f ξ ∂(resample P y (move v (domain n) ∩ T) τ).toMeasure| ≤ Z (y,σ) + Z (y,τ) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  refine ⟨ε,prefactor C,rate,hε,prefactor_pos hC,rate_pos,?_⟩
  intro ν A _ _ _ o L N P ρ _ v m n hn hν hp T hT
  let U := move v (domain n)
  let O := move v (rim n)
  let k := depth m n
  let μ := ρ ⊗ₘ P.posterior ν N
  let r (i : Site) (p : Word A N × Ω) : ℝ := if i ∈ U then P.localError i p.1 p.2 else 0
  have hrm (i : Site) : Measurable (r i) := by
    by_cases hi : i ∈ U
    · have h := P.measurable_score N U i
      simp only [P.world_score hi] at h
      simpa only [r,ite_eq_left hi] using h
    · simpa only [r,ite_eq_right hi] using measurable_const
  have hsamp : Samples μ r ε := by
    refine ⟨hrm,fun i p => ?_,fun S hS => ?_⟩
    · unfold r
      split
      · exact P.localError_mem ..
      · exact ⟨le_rfl,zero_le_one⟩
    · by_cases hsub : S ⊆ U
      · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) (hp S hsub hS)
        exact Finset.prod_congr rfl fun i hi =>
          (ite_eq_left (hsub hi)).trans (congrFun (P.world_score (hsub hi) p.1) p.2).symm
      · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hsub
        have he (p : Word A N × Ω) : ∏ j ∈ S, r j p = 0 :=
          Finset.prod_eq_zero hi (ite_eq_right hi')
        simp only [he,integral_zero]
        exact pow_nonneg hε.le _
  obtain ⟨W,⟨B,hB⟩,hW,hmean,hpay⟩ := hc hsamp O k
  have hWy (y : Word A N) : Test (fun σ => W (y,σ)) B := hB.comp measurable_prodMk_left
  let M (p : Word A N × Ω) := ∫ τ, W (p.1,τ) ∂(resample P p.1 (U ∩ T) p.2).toMeasure
  have hM : Test M B :=
    ⟨measurable_from_prod_countable_right fun y => (resample_test (hWy y)).1,
      fun p => (resample_test (hWy p.1)).2 p.2⟩
  have hstay : (∫ p, M p ∂μ) = ∫ p, W p ∂μ := by
    rw [Measure.integral_compProd (hM.integrable _),Measure.integral_compProd (hB.integrable _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact Stress.Fixed.Construction.Posterior.conditioned.updates _ (P.measurable_code y) 0
      (hν _ (Block.region_mono Finset.inter_subset_left)) (hWy y)
  let e := Real.exp (-(decay*k))
  have he : 0 ≤ e := (Real.exp_pos _).le
  let a := O.card * Real.exp charge
  have ha : 0 ≤ a := by positivity
  have hM₀ (p : Word A N × Ω) : 0 ≤ M p := integral_nonneg fun τ => hW _
  refine ⟨fun p => e * (a + 2 * M p),⟨e * (a + 2 * B),?_⟩,?_,?_,?_⟩
  · refine ⟨(measurable_const.add (hM.1.const_mul 2)).const_mul _,fun p => ?_⟩
    rw [abs_of_nonneg (by have := hM₀ p; positivity)]
    have := (le_abs_self _).trans (hM.2 p)
    exact mul_le_mul_of_nonneg_left (by linarith only [this]) he
  · intro p
    have := hM₀ p
    positivity
  · have hcard : O.card = (rim n).card := Finset.card_map _
    have hq : (∫ p, e * (a + 2 * M p) ∂μ) = e * (a + 2 * ∫ p, W p ∂μ) := by
      have h₁ : (∫ p, 2 * M p ∂μ) = 2 * ∫ p, W p ∂μ := by rw [integral_const_mul,hstay]
      have h₂ : (∫ _, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
      rw [integral_const_mul,integral_add (integrable_const a) ((hM.integrable μ).const_mul 2),h₁,h₂]
    have hl := long hC hn
    rw [← hcard] at hl
    refine hq.trans_le ((mul_le_mul_of_nonneg_left ?_ he).trans hl)
    linarith only [hmean]
  · intro y σ τ hs f hf hl
    have h := pair_compare (P := P) (y := y) (guard_move (guard hn) v) hT (hWy y) (fun z => hW _)
      (fun q hq S hS hr' z => hpay q hq S hS hr' (y,z)) hf hl hs
    refine h.trans_eq ?_
    unfold e a M
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
