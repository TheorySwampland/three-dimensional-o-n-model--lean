module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mean over the true joint law of spins and letters. The bound
holds for every set of resampled blocks at once and for all tests of
one block, also if the test is chosen after the sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Probe
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain rim depth guard rate rate_pos prefactor prefactor_pos long)
open Recovery.Letter (Sensor Word)
open Block (tile)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

private theorem mem_moved {v x : Site} {S : Finset Site} : x ∈ move v S ↔ x - v ∈ S := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    have hx : x = v + i := he.symm
    rwa [hx,add_sub_cancel_left]
  · intro h
    exact Finset.mem_map.mpr ⟨_,h,add_sub_cancel v x⟩

theorem guard_move {V O K : Finset Site} {k : ℕ} (h : Guard V O K k) (v : Site) :
    Guard (move v V) (move v O) (move v K) k := by
  refine ⟨(Finset.disjoint_map _).mpr h.disjoint,fun x hx u hu hd => ?_,
    Finset.map_subset_map.mpr h.inside,fun u hu o ho => ?_⟩
  · refine mem_moved.mpr (h.shell _ (mem_moved.mp hx) _ (mt mem_moved.mpr hu) ?_)
    rwa [sub_sub_sub_cancel_right]
  · have hh := h.distant _ (mem_moved.mp hu) _ (mem_moved.mp ho)
    rwa [sub_sub_sub_cancel_right] at hh

variable {ν : ProbabilityMeasure Ω}

theorem resample_separation (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L N : ℕ} {P : Sensor A o L} {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ],
      P.Records ν ρ → ∀ {v : Site} {n : ℕ}, 16 ≤ n → P.Small N (move v (domain n)) δ →
      ∀ T : Finset Site, v ∈ T → ∃ Z : Word A N × Ω → ℝ, (∃ B, Test Z B) ∧ (∀ p, 0 ≤ Z p) ∧
        (∫ p, Z p ∂ρ ⊗ₘ P.posterior ν N) ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*n)) ∧
        ∀ (y : Word A N) (σ : Ω) (f : Ω → ℝ), Test f 1 → DependsOn f (tile o L v : Set Site) →
          |(∫ τ, f τ ∂(resample P y (move v (domain n) ∩ T) σ).toMeasure) -
            ∫ τ, f τ ∂(resample P y T σ).toMeasure| ≤ Z (y,σ) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  obtain ⟨δ,hδ,hp⟩ := Sensor.product hν ht hε
  refine ⟨δ,2*prefactor C,rate,hδ,mul_pos two_pos (prefactor_pos hC),rate_pos,?_⟩
  intro A _ _ _ o L N P ρ _ hr v n hn hs T hT
  let U := move v (domain n)
  let O := move v (rim n)
  let k := depth 0 n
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
      · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) (hp hr hs S hsub hS)
        exact Finset.prod_congr rfl fun i hi =>
          (ite_eq_left (hsub hi)).trans (congrFun (P.world_score (hsub hi) p.1) p.2).symm
      · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hsub
        have he (p : Word A N × Ω) : ∏ j ∈ S, r j p = 0 :=
          Finset.prod_eq_zero hi (ite_eq_right hi')
        simp only [he,integral_zero]
        exact pow_nonneg hε.le _
  obtain ⟨W,⟨B,hB⟩,hW,hmean,hpay⟩ := hc hsamp O k
  have hWy (y : Word A N) : Test (fun σ => W (y,σ)) B := hB.comp measurable_prodMk_left
  let M (V : Finset Site) (p : Word A N × Ω) := ∫ τ, W (p.1,τ) ∂(resample P p.1 V p.2).toMeasure
  have hM (V : Finset Site) : Test (M V) B :=
    ⟨measurable_from_prod_countable_right fun y => (resample_test (hWy y)).1,
      fun p => (resample_test (hWy p.1)).2 p.2⟩
  have hstay (V : Finset Site) : (∫ p, M V p ∂μ) = ∫ p, W p ∂μ := by
    rw [Measure.integral_compProd ((hM V).integrable _),Measure.integral_compProd (hB.integrable _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
      (free_isGibbs hν) _ (hWy y)
  let e := 2 * Real.exp (-(decay*k))
  have he : 0 ≤ e := by positivity
  let a := O.card * Real.exp charge
  have ha : 0 ≤ a := by positivity
  refine ⟨fun p => e * (a + M (U ∩ T) p + M T p),⟨e * (a + B + B),?_⟩,?_,?_,?_⟩
  · refine ⟨((measurable_const.add (hM _).1).add (hM _).1).const_mul _,fun p => ?_⟩
    rw [abs_mul,abs_of_nonneg he]
    refine mul_le_mul_of_nonneg_left ((abs_add_three ..).trans ?_) he
    rw [abs_of_nonneg ha]
    exact add_le_add (add_le_add le_rfl ((hM _).2 p)) ((hM _).2 p)
  · intro p
    have h (V : Finset Site) : 0 ≤ M V p := integral_nonneg fun τ => hW _
    have h₁ := h (U ∩ T)
    have h₂ := h T
    positivity
  · have hi : Integrable (fun p => a + M (U ∩ T) p) μ :=
      (integrable_const a).add ((hM (U ∩ T)).integrable μ)
    have hq : (∫ p, e * (a + M (U ∩ T) p + M T p) ∂μ) = e * (a + (∫ p, W p ∂μ) + ∫ p, W p ∂μ) := by
      rw [integral_const_mul,integral_add hi ((hM T).integrable μ),
        integral_add (integrable_const a) ((hM (U ∩ T)).integrable μ),hstay,hstay,
        integral_const,probReal_univ,one_smul]
    have hcard : O.card = (rim n).card := Finset.card_map _
    have hl := long hC (show 0+16 ≤ n by omega)
    simp only [Nat.cast_zero,sub_zero] at hl
    refine hq.trans_le ?_
    have hm : e * (a + (∫ p, W p ∂μ) + ∫ p, W p ∂μ) ≤
        e * (a + 2 * (O.card * (C * Real.exp (decay/2*k)))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmean]) he
    refine hm.trans ?_
    unfold e a
    rw [hcard]
    have h₂ := mul_le_mul_of_nonneg_left hl zero_le_two
    refine le_trans (le_of_eq ?_) (h₂.trans (le_of_eq ?_))
    · unfold k
      ring
    · ring
  · intro y σ f hf hl
    refine resample_compare (P := P) (y := y) (σ := σ) (O := O) (k := k) (v := v) ?_ hT (hWy y)
      (fun z => hW _) (fun q hq S hS hr' z => hpay q hq S hS hr' (y,z)) hf hl
    have hg := guard_move (guard (show 0+16 ≤ n by omega)) v
    have hv : v ∈ move v (box 0) := by
      rw [mem_moved,sub_self,Critical.mem_box_norm,norm_zero]
      exact Nat.cast_nonneg _
    exact ⟨hg.disjoint,hg.shell,Finset.singleton_subset_iff.mpr (hg.inside hv),
      fun u hu => hg.distant u ((Finset.mem_singleton.mp hu).symm ▸ hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
