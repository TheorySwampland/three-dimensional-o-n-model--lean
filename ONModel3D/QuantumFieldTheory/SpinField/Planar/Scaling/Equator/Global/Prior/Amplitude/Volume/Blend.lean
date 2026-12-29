module

public import ONModel3D.StatisticalMechanics.FiniteVolume
public import Mathlib.Probability.ProductMeasure

/-! # Averages over the unread spins

Two independent samples of product Haar measure can be glued along any
finite set of sites. All marginal densities are averages of this kind. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

abbrev Config := SpinConfiguration 2

/-- Independent uniform spins on the whole lattice. -/
def haar : Measure Config := Measure.infinitePi fun _ : Site => sphereLaw 2

instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

variable {S T : Finset Site} {D E : Set Site} {f g : Config → ℝ} {σ τ ρ : Config} {x : Site}

/-- Keep the first configuration on `S` and take the second one elsewhere. -/
def blend (S : Finset Site) (σ τ : Config) : Config := fun x => if x ∈ S then σ x else τ x

theorem blend_of_mem (h : x ∈ S) : blend S σ τ x = σ x := ite_eq_left h

theorem blend_of_notMem (h : x ∉ S) : blend S σ τ x = τ x := ite_eq_right h

theorem continuous_blend (S : Finset Site) :
    Continuous fun p : Config × Config => blend S p.1 p.2 := by
  refine continuous_pi fun x => ?_
  by_cases h : x ∈ S
  · exact ((continuous_apply x).comp (continuous_fst (X := Config) (Y := Config))).congr
      fun p => (blend_of_mem h).symm
  exact ((continuous_apply x).comp (continuous_snd (X := Config) (Y := Config))).congr
    fun p => (blend_of_notMem h).symm

theorem blend_blend (h : S ⊆ T) (σ τ ρ : Config) :
    blend T (blend S σ τ) ρ = blend S σ (blend T τ ρ) := by
  funext x
  by_cases hs : x ∈ S
  · rw [blend_of_mem (h hs),blend_of_mem hs,blend_of_mem hs]
  rw [blend_of_notMem hs]
  by_cases ht : x ∈ T
  · rw [blend_of_mem ht,blend_of_notMem hs,blend_of_mem ht]
  rw [blend_of_notMem ht,blend_of_notMem ht]

theorem blend_preserving (S : Finset Site) :
    MeasurePreserving (fun p : Config × Config => blend S p.1 p.2) (haar.prod haar) haar := by
  refine ⟨(continuous_blend S).measurable,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hs : (fun p : Config × Config => blend S p.1 p.2) ⁻¹' (s : Set Site).pi t =
      (((s.filter (· ∈ S) : Finset Site) : Set Site).pi t) ×ˢ
        (((s.filter (· ∉ S) : Finset Site) : Set Site).pi t) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Finset.coe_filter,Set.mem_ofPred_eq,
      Finset.mem_coe]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa only [blend_of_mem hi.2] using h i hi.1,
        fun i hi => by simpa only [blend_of_notMem hi.2] using h i hi.1⟩
    rintro ⟨h₁,h₂⟩ i hi
    by_cases hm : i ∈ S
    · rw [blend_of_mem hm]
      exact h₁ i ⟨hi,hm⟩
    rw [blend_of_notMem hm]
    exact h₂ i ⟨hi,hm⟩
  rw [Measure.map_apply (continuous_blend S).measurable
      (MeasurableSet.pi s.countable_toSet fun i _ => ht i),hs,Measure.prod_prod,haar,
    Measure.infinitePi_pi _ (fun i _ => ht i),Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s _ _

theorem integrable (hf : Continuous f) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_pair {f : Config × Config → ℝ} (hf : Continuous f) :
    Integrable f (haar.prod haar) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Average over the spins outside `S`. -/
def mean (S : Finset Site) (f : Config → ℝ) (σ : Config) : ℝ := ∫ τ, f (blend S σ τ) ∂haar

theorem continuous_parameter {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] {f : X × Config → ℝ} (hf : Continuous f) :
    Continuous fun x => ∫ τ, f (x,τ) ∂haar := by
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (bound := fun _ => M)
    (fun x => (hf.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => .of_forall fun τ => hm _ trivial) (integrable_const M)
    (.of_forall fun τ => hf.comp (Continuous.prodMk_left τ))

theorem continuous_mean (hf : Continuous f) (S : Finset Site) : Continuous (mean S f) :=
  continuous_parameter (hf.comp (continuous_blend S))

theorem integral_blend_of (S : Finset Site) (hf : Integrable f haar) :
    (∫ σ, ∫ τ, f (blend S σ τ) ∂haar ∂haar) = ∫ σ, f σ ∂haar := by
  have h := integral_map (μ := haar.prod haar) (continuous_blend S).measurable.aemeasurable
    (f := f) (by rw [(blend_preserving S).map_eq]; exact hf.aestronglyMeasurable)
  rw [(blend_preserving S).map_eq] at h
  exact (integral_prod _ ((blend_preserving S).integrable_comp_of_integrable hf)).symm.trans h.symm

theorem integral_blend (S : Finset Site) (hf : Continuous f) :
    (∫ σ, ∫ τ, f (blend S σ τ) ∂haar ∂haar) = ∫ σ, f σ ∂haar :=
  integral_blend_of S (integrable hf haar)

theorem integral_mean (S : Finset Site) (hf : Continuous f) :
    (∫ σ, mean S f σ ∂haar) = ∫ σ, f σ ∂haar := integral_blend S hf

theorem mean_mean (hf : Continuous f) (h : S ⊆ T) : mean S (mean T f) = mean S f := by
  funext σ
  simp only [mean,blend_blend h]
  exact integral_blend (f := fun ρ => f (blend S σ ρ)) T
    (hf.comp ((continuous_blend S).comp (Continuous.prodMk_right σ)))

theorem mean_mul (hg : DependsOn g (S : Set Site)) (f : Config → ℝ) (σ : Config) :
    mean S (fun τ => g τ * f τ) σ = g σ * mean S f σ := by
  rw [mean,mean,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  exact congrArg (· * _) (hg fun x hx => blend_of_mem hx)

theorem mean_of_depends (hf : DependsOn f (S : Set Site)) (σ : Config) : mean S f σ = f σ := by
  have h : ∀ τ, f (blend S σ τ) = f σ := fun τ => hf fun x hx => blend_of_mem hx
  simp only [mean,h,integral_const,probReal_univ,one_smul]

theorem mean_depends (hf : DependsOn f D) (S : Finset Site) :
    DependsOn (mean S f) (D ∩ S) := by
  intro σ τ h
  refine integral_congr_ae (.of_forall fun ρ => hf fun x hx => ?_)
  by_cases hs : x ∈ S
  · rw [blend_of_mem hs,blend_of_mem hs]
    exact h x ⟨hx,hs⟩
  rw [blend_of_notMem hs,blend_of_notMem hs]

theorem mean_depends' (f : Config → ℝ) (S : Finset Site) : DependsOn (mean S f) S :=
  (Set.univ_inter (S : Set Site)) ▸ mean_depends (dependsOn_univ f) S

theorem integral_mean_mul_of (hf : Integrable (fun σ => f σ * g σ) haar)
    (h : DependsOn g (S : Set Site)) :
    (∫ σ, mean S f σ * g σ ∂haar) = ∫ σ, f σ * g σ ∂haar := by
  refine Eq.trans ?_ (integral_blend_of S hf)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he := mean_mul h f σ
  dsimp only
  rw [mul_comm,← he]
  exact congrArg (fun F => mean S F σ) (funext fun _ => mul_comm _ _)

theorem integral_mean_mul (hf : Continuous f) (hg : Continuous g)
    (h : DependsOn g (S : Set Site)) :
    (∫ σ, mean S f σ * g σ ∂haar) = ∫ σ, f σ * g σ ∂haar :=
  integral_mean_mul_of (integrable (hf.mul hg) haar) h

theorem mean_inter (hf : DependsOn f (T : Set Site)) (S : Finset Site) :
    mean S f = mean (S ∩ T) f := by
  funext σ
  refine integral_congr_ae (.of_forall fun τ => hf fun x hx => ?_)
  by_cases hs : x ∈ S
  · rw [blend_of_mem hs,blend_of_mem (Finset.mem_inter.mpr ⟨hs,hx⟩)]
  rw [blend_of_notMem hs,blend_of_notMem (mt (fun h => (Finset.mem_inter.mp h).1) hs)]

theorem mean_pos (hf : Continuous f) (hp : ∀ σ, 0 < f σ) (S : Finset Site) (σ : Config) :
    0 < mean S f σ := by
  have hc : Continuous fun τ => f (blend S σ τ) :=
    hf.comp ((continuous_blend S).comp (Continuous.prodMk_right σ))
  refine (integral_pos_iff_support_of_nonneg (fun τ => (hp _).le) (integrable hc haar)).mpr ?_
  rw [Function.support_eq_univ (fun τ => (hp _).ne'),measure_univ]
  exact zero_lt_one

/-- Independence of two observations with no common site. -/
theorem integral_mul (hf : Continuous f) (hg : Continuous g) (C : Finset Site)
    (h₁ : DependsOn f (C : Set Site)) (h₂ : DependsOn g (C : Set Site)ᶜ) :
    (∫ σ, f σ * g σ ∂haar) = (∫ σ, f σ ∂haar) * ∫ σ, g σ ∂haar := by
  refine (integral_blend C (hf.mul hg)).symm.trans ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  exact congrArg₂ (· * ·) (h₁ fun x hx => blend_of_mem hx) (h₂ fun x hx => blend_of_notMem hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
