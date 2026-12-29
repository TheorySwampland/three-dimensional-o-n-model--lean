module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
import Mathlib.Tactic.Ring

/-! Gibbs integrals without normalization. The integral over a union
is an integral over the first part of the integral over the second,
times the weight of the bonds which do not meet the second part. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (gibbsAverage IsBoundedObservable)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

/-- The integral of F times the Boltzmann weight over the spins of B. -/
@[expose] def total (B : Finset Site) (F : Ω → ℝ) (σ : Ω) : ℝ :=
  ∫ η, F (fillRegion B σ η) * weight betaChi B (fun x => (σ x).val) η ∂reference 2 B

/-- The weight of the bonds which meet V but not D. -/
@[expose] def rimWeight (V D : Finset Site) (σ : Ω) : ℝ :=
  Real.exp (betaChi * ∑ e ∈ incidentBonds (V ∪ D) \ incidentBonds D,
    ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ)

theorem rimWeight_pos (V D : Finset Site) (σ : Ω) : 0 < rimWeight V D σ := Real.exp_pos _

variable {B V D : Finset Site} {F G : Ω → ℝ} {σ τ : Ω}

private def join (h : Disjoint V D) (ξ : Pattern 2 V) (η : Pattern 2 D) : Pattern 2 (V ∪ D) :=
  MeasurableEquiv.piFinsetUnion (fun _ => Spin 2) h (ξ, η)

private theorem fill_join (h : Disjoint V D) (σ : Ω) (ξ : Pattern 2 V) (η : Pattern 2 D) :
    fillRegion (V ∪ D) σ (join h ξ η) = fillRegion D (fillRegion V σ ξ) η := by
  funext x
  by_cases hx : x ∈ D
  · have hu : x ∈ V ∪ D := Finset.mem_union_right _ hx
    simp only [fillRegion,dite_eq_left hu,dite_eq_left hx]
    exact Equiv.piFinsetUnion_right (fun _ => Spin 2) h (f := ξ) (g := η) hx hu
  by_cases ht : x ∈ V
  · have hu : x ∈ V ∪ D := Finset.mem_union_left _ ht
    simp only [fillRegion,dite_eq_left hu,dite_eq_right hx,dite_eq_left ht]
    exact Equiv.piFinsetUnion_left (fun _ => Spin 2) h (f := ξ) (g := η) ht hu
  · simp [fillRegion,hx,ht]

private theorem weight_join (h : Disjoint V D) (σ : Ω) (ξ : Pattern 2 V) (η : Pattern 2 D) :
    weight betaChi (V ∪ D) (fun x => (σ x).val) (join h ξ η) =
      rimWeight V D (fillRegion V σ ξ) *
        weight betaChi D (fun x => (fillRegion V σ ξ x).val) η := by
  rw [weight_fill,weight_fill,fill_join,rimWeight,← Real.exp_add,← mul_add]
  refine congrArg (fun t : ℝ => Real.exp (betaChi * t)) ?_
  rw [← Finset.sum_sdiff (incident_mono (Finset.subset_union_right (s₁ := V) (s₂ := D)))]
  refine congrArg (· + _) (Finset.sum_congr rfl fun e he => ?_)
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_incident.mpr (Finset.mem_sdiff.mp he).2)
  have hf {x : Site} (hx : x ∉ D) : fillRegion D (fillRegion V σ ξ) η x = fillRegion V σ ξ x := by
    simp only [fillRegion,dite_eq_right hx]
  change ⟪_,(fillRegion D (fillRegion V σ ξ) η (target e)).val⟫_ℝ = _
  rw [hf h₁,hf h₂]

private theorem weight_pos (B : Finset Site) (b : Site → SpinSpace 2) (η : Pattern 2 B) :
    0 < weight betaChi B b η := Real.exp_pos _

theorem integrable_total (hF : IsBoundedObservable F) (B : Finset Site) (σ : Ω) :
    Integrable (fun η => F (fillRegion B σ η) * weight betaChi B (fun x => (σ x).val) η)
      (reference 2 B) := by
  obtain ⟨C,hC⟩ := hF.2
  have hm := (hF.1.comp (continuous_fill B σ).measurable).aestronglyMeasurable (μ := reference 2 B)
  exact (integrable_weight betaChi B _).bdd_mul hm (.of_forall fun η => hC _)

theorem total_union (h : Disjoint V D) (hF : IsBoundedObservable F) (σ : Ω) :
    total (V ∪ D) F σ = ∫ ξ, rimWeight V D (fillRegion V σ ξ) *
      total D F (fillRegion V σ ξ) ∂reference 2 V := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => Spin 2) h
  have mp : MeasurePreserving e ((reference 2 V).prod (reference 2 D)) (reference 2 (V ∪ D)) :=
    measurePreserving_piFinsetUnion h (fun _ => sphereLaw 2)
  have hi := integrable_total hF (V ∪ D) σ
  refine (mp.integral_comp e.measurableEmbedding _).symm.trans
    ((integral_prod _ (mp.integrable_comp_of_integrable hi)).trans ?_)
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  unfold total
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  change F (fillRegion (V ∪ D) σ (join h ξ η)) * weight betaChi (V ∪ D) _ (join h ξ η) = _
  rw [weight_join,fill_join]
  ring

theorem total_fill (F : Ω → ℝ) (B : Finset Site) (σ : Ω) (η : Pattern 2 B) :
    total B F (fillRegion B σ η) = total B F σ := by
  simp only [total,weight_fill,fill_twice]

theorem total_congr (h : ∀ x ∉ B, σ x = τ x) (F : Ω → ℝ) : total B F σ = total B F τ := by
  have he : σ = fillRegion B τ (fun i => σ i.val) := by
    funext x
    by_cases hx : x ∈ B
    · simp only [fillRegion,dite_eq_left hx]
    · simp only [fillRegion,dite_eq_right hx,h x hx]
  rw [he,total_fill]

theorem total_pos (hF : IsBoundedObservable F) (hp : ∀ σ, 0 < F σ) (B : Finset Site) (σ : Ω) :
    0 < total B F σ := by
  refine (integral_pos_iff_support_of_nonneg (fun η => (mul_pos (hp _) (weight_pos ..)).le)
    (integrable_total hF B σ)).mpr ?_
  have hs : Function.support (fun η : Pattern 2 B =>
      F (fillRegion B σ η) * weight betaChi B (fun x => (σ x).val) η) = Set.univ :=
    Set.eq_univ_of_forall fun η => (mul_pos (hp _) (weight_pos ..)).ne'
  rw [hs]
  have : IsProbabilityMeasure (reference 2 B) := by unfold reference; infer_instance
  exact measure_univ (μ := reference 2 B) ▸ one_pos

theorem total_average (hF : Measurable F) (B : Finset Site) (σ : Ω) :
    gibbsAverage B F σ = total B F σ / total B (fun _ => 1) σ := by
  rw [Stress.Fixed.gibbsAverage_finite hF,finiteExpectation]
  simp only [total,one_mul]

theorem measurable_total (hF : IsBoundedObservable F) (B : Finset Site) :
    Measurable (total B F) := by
  have h₁ : Measurable (total B fun _ => 1) := by
    have hc : Continuous fun p : Ω × Pattern 2 B => weight betaChi B (fun x => (p.1 x).val) p.2 :=
      continuous_weight_param continuous_const (continuous_pi fun x =>
        continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst)) continuous_snd
    unfold total
    simp only [one_mul]
    exact (hc.stronglyMeasurable.integral_prod_right (ν := reference 2 B)).measurable
  have he : total B F = fun σ => gibbsAverage B F σ * total B (fun _ => 1) σ := by
    funext σ
    have hp := total_pos (F := fun _ => (1:ℝ)) ⟨measurable_const,1,fun _ => by norm_num⟩
      (fun _ => one_pos) B σ
    rw [total_average hF.1,div_mul_cancel₀ _ hp.ne']
  rw [he]
  exact (hF.gibbsAverage B).1.mul h₁

/-- A factor which does not see the spins of B leaves the integral. -/
theorem total_pull (h : ∀ σ τ : Ω, (∀ x ∉ B, σ x = τ x) → G σ = G τ) (F : Ω → ℝ) (σ : Ω) :
    total B (fun τ => G τ * F τ) σ = G σ * total B F σ := by
  unfold total
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  have he : G (fillRegion B σ η) = G σ := h _ _ fun x hx => by
    simp only [fillRegion,dite_eq_right hx]
  dsimp only
  rw [he]
  ring

theorem rimWeight_congr {D' : Finset Site} (hD : D' ⊆ D)
    (h : ∀ e : Site × Fin 3, ¬((e.1 ∈ V ∧ target e ∈ D \ D') ∨ (target e ∈ V ∧ e.1 ∈ D \ D')))
    (hV : Disjoint V D) (σ : Ω) : rimWeight V D σ = rimWeight V D' σ := by
  have hs : incidentBonds (V ∪ D) \ incidentBonds D = incidentBonds (V ∪ D') \ incidentBonds D' := by
    refine Finset.ext fun e => ?_
    have hv {x : Site} (hx : x ∈ V) : x ∉ D := Finset.disjoint_left.mp hV hx
    have he := h e
    simp only [Finset.mem_sdiff,mem_incident,Finset.mem_union] at he ⊢
    have h₁ := @hD e.1
    have h₂ := @hD (target e)
    have h₃ := @hv e.1
    have h₄ := @hv (target e)
    tauto
  rw [rimWeight,rimWeight,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
