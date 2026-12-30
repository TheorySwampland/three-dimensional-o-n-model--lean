module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Reference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A family of walls between two sets, each made of a bounded number of
pieces, controls every fixed moment of the comparison of the two sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Chain.Scale.Report.Gain.Carrier (mixed)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The pieces U of a wall, read in their order around the points o. -/
structure Wall (B A C : Finset Site) (L M : ℕ) (o : ℕ → Site) (U : ℕ → Finset Site) : Prop where
  left : A ⊆ rest B U M
  right : C ⊆ rest B U M
  zero : ∀ σ, mixed (rest B U M) A C σ = 0
  fresh : ∀ j < M, U j ⊆ rest B U j
  small : ∀ j < M, U j ⊆ move (o j) (box (3*L+1))
  rect : ∀ j < M, ∃ K : Finset (Site × Site), K.card ≤ 343 ∧ pins (o j) L (rest B U j) = K.biUnion Layer.rect
  away : ∀ j < M, Disjoint A (move (o j) (box (4 * width L)))

private theorem compact_integrable {f : Ω → ℝ} (hf : Continuous f) (ν : ProbabilityMeasure Ω) :
    Integrable f ν.toMeasure := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The mean likelihood of the opposite sign. -/
theorem mixed_negative (hν : IsFreeBoundaryState betaChi ν) {B A C : Finset Site} (hA : A ⊆ B)
    (hC : C ⊆ B) (hd : Disjoint A C) (h : Apart A C) :
    Integrable (fun σ => Real.exp (-mixed B A C σ)) ν.toMeasure ∧
      (∫ σ, Real.exp (-mixed B A C σ) ∂ν.toMeasure) ≤ 1 := by
  have he (σ : Ω) : Real.exp (-mixed B A C σ) = cond B A σ / cond (B \ C) A σ := by
    rw [mixed_eq hA hC h,neg_sub,← Real.log_div (cond_pos ..).ne' (cond_pos ..).ne',
      Real.exp_log (div_pos (cond_pos ..) (cond_pos ..))]
  have ha : A ⊆ B \ C := subset_sdiff.mpr ⟨hA,hd⟩
  simp only [he]
  exact ⟨compact_integrable ((continuous_cond B A).div (continuous_cond _ A) fun σ => (cond_pos ..).ne') ν,
    (normal_cond hA sdiff_subset).mean ha (inRegion_of_gibbs (free_isGibbs hν) _)⟩

/-- The three kinds of likelihood ratios of one wall. -/
def error (B A C : Finset Site) (L M : ℕ) (o : ℕ → Site) (U : ℕ → Finset Site) :
    Option (ℕ × Bool) → Ω → ℝ
  | none => fun σ => cond (B \ C) A σ / cond (rest B U M \ C) A σ
  | some (j,true) => if j < M then
      fun σ => cond (rest B U j \ A) (U j) σ / cond (core (o j) L (rest B U j)) (U j) σ else fun _ => 1
  | some (j,false) => if j < M then
      fun σ => known (Block.law (o j) (5 * width L)) (pins (o j) L (rest B U j)) (U j) σ / cond (rest B U j) (U j) σ
      else fun _ => 1

variable {B A C : Finset Site} {L M : ℕ} {o : ℕ → Site} {U : ℕ → Finset Site}

theorem error_pos (i : Option (ℕ × Bool)) (σ : Ω) : 0 < error B A C L M o U i σ := by
  rcases i with _ | ⟨j,_ | _⟩
  · exact div_pos (cond_pos ..) (cond_pos ..)
  · by_cases hj : j < M
    · simp only [error,ite_eq_left hj]
      exact div_pos (known_pos ..) (cond_pos ..)
    · simp only [error,ite_eq_right hj,zero_lt_one]
  · by_cases hj : j < M
    · simp only [error,ite_eq_left hj]
      exact div_pos (cond_pos ..) (cond_pos ..)
    · simp only [error,ite_eq_right hj,zero_lt_one]

theorem Wall.error_mean (w : Wall B A C L M o U) (hν : IsFreeBoundaryState betaChi ν)
    (hA : A ⊆ B) (hd : Disjoint A C) (i : Option (ℕ × Bool)) :
    Integrable (error B A C L M o U i) ν.toMeasure ∧ (∫ σ, error B A C L M o U i σ ∂ν.toMeasure) ≤ 1 := by
  have hr (N : Finset Site) : InRegion betaChi N ν := inRegion_of_gibbs (free_isGibbs hν) N
  have ho (j : ℕ) (hj : j < M) : U j ⊆ core (o j) L (rest B U j) := subset_inter (w.fresh j hj)
    ((w.small j hj).trans (map_subset_map.mpr (Critical.Cut.box_subset (by unfold width; omega))))
  have one : Integrable (fun _ : Ω => (1:ℝ)) ν.toMeasure ∧ (∫ _ : Ω, (1:ℝ) ∂ν.toMeasure) ≤ 1 :=
    ⟨integrable_const _,by simp⟩
  rcases i with _ | ⟨j,_ | _⟩
  · exact ⟨compact_integrable ((continuous_cond _ A).div (continuous_cond _ A) fun σ => (cond_pos ..).ne') ν,
      (normal_cond (subset_sdiff.mpr ⟨hA,hd⟩) (sdiff_subset_sdiff sdiff_subset (Subset.refl C))).mean
        (subset_sdiff.mpr ⟨w.left,hd⟩) (hr _)⟩
  · by_cases hj : j < M
    · simp only [error,ite_eq_left hj]
      have hp : pins (o j) L (rest B U j) ∪ U j ⊆ scope (o j) L := union_subset sdiff_subset
        ((ho j hj).trans ((subset_neighborhood _).trans (core_inside _ _ _)))
      exact ⟨compact_integrable ((continuous_known _ _ _).div (continuous_cond _ _) fun σ => (cond_pos ..).ne') ν,
        (normal_known ((law_region (o j) L).mono hp) (w.fresh j hj) sdiff_disjoint).mean (w.fresh j hj) (hr _)⟩
    · simpa only [error,ite_eq_right hj] using one
  · by_cases hj : j < M
    · simp only [error,ite_eq_left hj]
      have hc : core (o j) L (rest B U j) ⊆ rest B U j \ A := fun x hx => mem_sdiff.mpr
        ⟨(mem_inter.mp hx).1,fun ha => disjoint_left.mp (w.away j hj) ha (mem_inter.mp hx).2⟩
      exact ⟨compact_integrable ((continuous_cond _ _).div (continuous_cond _ _) fun σ => (cond_pos ..).ne') ν,
        (normal_cond ((ho j hj).trans hc) hc).mean (ho j hj) (hr _)⟩
    · simpa only [error,ite_eq_right hj] using one

theorem Wall.upper (w : Wall B A C L M o U) (hA : A ⊆ B) (hC : C ⊆ B) (h : Apart A C) {M' : ℕ}
    (hM : M ≤ M') (σ : Ω) :
    mixed B A C σ ≤ (∑ j ∈ range M, surprise (o j) L (rest B U j) (U j) σ) +
      ∑ i : Option (Fin M' × Bool), max (Real.log (error B A C L M o U (i.map fun p => (p.1.val,p.2)) σ)) 0 := by
  rw [expand hA hC h U M w.left w.right (w.zero σ) (fun j => core (o j) L (rest B U j))
    (fun j => known (Block.law (o j) (5 * width L)) (pins (o j) L (rest B U j)) (U j)) fun j => known_pos ..]
  have part (b : Bool) (f : ℕ → ℝ)
      (hf : ∀ j < M, f j ≤ max (Real.log (error B A C L M o U (some (j,b)) σ)) 0) :
      (∑ j ∈ range M, f j) ≤ ∑ j : Fin M', max (Real.log (error B A C L M o U (some (j.val,b)) σ)) 0 := by
    refine (sum_le_sum fun j hj => hf j (mem_range.mp hj)).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => max (Real.log (error B A C L M o U (some (j,b)) σ)) 0) M']
    exact sum_le_sum_of_subset_of_nonneg (range_mono hM) fun _ _ _ => le_max_right _ _
  have h₁ := part true (fun j => Real.log (cond (rest B U j \ A) (U j) σ / cond (core (o j) L (rest B U j)) (U j) σ))
    fun j hj => by
      simp only [error,ite_eq_left hj]
      exact le_max_left _ _
  have h₂ := part false (fun j => Real.log (known (Block.law (o j) (5 * width L)) (pins (o j) L (rest B U j)) (U j) σ /
      cond (rest B U j) (U j) σ)) fun j hj => by
    simp only [error,ite_eq_left hj]
    exact le_max_left _ _
  have h₃ : (∑ j ∈ range M, Real.log (cond (core (o j) L (rest B U j)) (U j) σ /
      known (Block.law (o j) (5 * width L)) (pins (o j) L (rest B U j)) (U j) σ)) ≤
        ∑ j ∈ range M, surprise (o j) L (rest B U j) (U j) σ := sum_le_sum fun _ _ => le_max_left _ _
  have h₄ : Real.log (cond (B \ C) A σ / cond (rest B U M \ C) A σ) ≤
      max (Real.log (error B A C L M o U none σ)) 0 := le_max_left _ _
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Option.map_none,Option.map_some,Fintype.sum_bool,sum_add_distrib]
  linarith only [h₁,h₂,h₃,h₄]

/-- Pieces of different walls have separate reference cubes. -/
theorem surprise_product (hν : IsFreeBoundaryState betaChi ν) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℕ in atTop, ∀ {n : ℕ} (z : Site) (c : Fin n → Site) (V U : Fin n → Finset Site),
      (∀ s t, s ≠ t → 64 < ‖c s - c t‖) →
      (∀ s, ∃ K : Finset (Site × Site), K.card ≤ 343 ∧ pins (center z L (c s)) L (V s) = K.biUnion Layer.rect) →
      (∀ s, U s ⊆ V s) → (∀ s, U s ⊆ move (center z L (c s)) (box (3*L+1))) →
      (∫ σ, ∏ s, (surprise (center z L (c s)) L (V s) (U s) σ + 1) ∂ν.toMeasure) ≤ D^n := by
  obtain ⟨C,hC,h⟩ := surprise_mean hν
  obtain ⟨E,hE,hc⟩ := Block.comparison hν Current.bounded_twist
  refine ⟨E*(C+1),by positivity,?_⟩
  filter_upwards [h] with L hL n z c V U hs hK hU hU'
  let F (s : Fin n) (σ : Ω) := surprise (center z L (c s)) L (V s) (U s) σ + 1
  have hF (s : Fin n) : Continuous (F s) := (continuous_surprise _ _ _ _).add continuous_const
  have hp (s σ) : 0 ≤ F s σ := add_nonneg (le_max_right _ _) zero_le_one
  have hj : Function.Injective c := fun s t he => by
    by_contra hn
    have := hs s t hn
    rw [he,sub_self,norm_zero] at this
    linarith only [this]
  let f : Site → Ω → ℝ := Function.extend c F fun _ _ => 1
  have hf (s) : f (c s) = F s := hj.extend_apply _ _ s
  have hb (s) : Stress.Fixed.IsBoundedObservable (F s) := by
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hF s).continuousOn
    exact ⟨(hF s).measurable,K,fun σ => hK σ (Set.mem_univ σ)⟩
  have hu (s) : U s ⊆ core (center z L (c s)) L (V s) := subset_inter (hU s)
    ((hU' s).trans (map_subset_map.mpr (Critical.Cut.box_subset (by unfold width; omega))))
  have hd (s) : DependsOn (F s) (scope (center z L (c s)) L : Set Site) := fun _ _ he =>
    congrArg (· + 1) (surprise_known (hu s) he)
  have key := hc L z (univ.image c) (by
    intro v hv w hw hne
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    exact hs s t fun he => hne (congrArg c he)) f
    (fun v hv => by
      obtain ⟨s,_,rfl⟩ := mem_image.mp hv
      rw [hf]
      exact hb s)
    (fun v hv => by
      obtain ⟨s,_,rfl⟩ := mem_image.mp hv
      rw [hf]
      exact hd s)
  simp only [prod_image hj.injOn,hf,abs_of_nonneg (hp _ _)] at key
  refine key.trans ((prod_le_prod₀ (fun s _ => mul_nonneg hE.le (integral_nonneg fun σ => hp s σ))
    fun s _ => mul_le_mul_of_nonneg_left ?_ hE.le).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin]))
  rw [integral_add (compact_integrable (continuous_surprise _ _ _ _) _) (integrable_const _),integral_const,
    probReal_univ,one_smul]
  exact add_le_add (hL _ _ _ (hK s) (hU s) (hU' s)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
