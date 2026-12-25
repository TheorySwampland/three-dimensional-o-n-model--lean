module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Cut

/-! The constant term is uniformly positive whenever the sites are separated. We first
open up the repeated coordinate projections one at a time and then use compactness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {p : Fin n → Space} {L : ℝ}

open Selector
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Metric

/-- The lower bound at arbitrary distinct points, with no restriction on their projections. -/
theorem balanced_margin (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (c : Fin n → Bool) (hc : (Finset.univ.filter fun k => c k = true).card =
      (Finset.univ.filter fun k => c k = false).card) (hL : 0 < L)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {x : ℕ → Fin n → Site}
    (hx : ∀ k, Tendsto (fun t => point (R t) (x t k)) atTop (𝓝 (p k)))
    (hp : Function.Injective p) (hb : ∀ k, ‖p k‖ < L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, (4 * L)⁻¹ ^ (n / 2) - η ≤
      mean i j ν (R t) (row (fun k => (false,c k)) (x t)) := by
  induction hcard : (ties p).card using Nat.strong_induction_on generalizing p x η with
  | ind m ih =>
    rcases (ties p).eq_empty_or_nonempty with h0 | h0
    · have ha (k l) (hkl : k ≠ l) : p k 0 ≠ p l 0 := by
        intro he
        have h1 := (mem_ties p k l).mpr ⟨hkl,he⟩
        rw [h0] at h1
        exact Finset.notMem_empty _ h1
      have h1 := plain_margin h hij hf ha hL hb hc
      simp only [Finset.card_univ,Fintype.card_fin,plain_all] at h1
      have h2 := row_corner_limit h hij hf ha hR hx c
      filter_upwards [hR.eventually h1,h2.eventually_const_lt (neg_neg_of_pos hη)]
        with t h3 h4
      linarith
    obtain ⟨b,z,hb0,hz,ht⟩ := cut_tie hp h0
    let u := Normal.diag 0 b hb0 1 (.inl rfl)
    have hu : u.v 0 = 1 := by simp [u,Normal.diag_v,Pi.single_eq_of_ne hb0]
    obtain ⟨M,hM,h1⟩ := upperStep_cost h hij hf hR hx hp hz u (by
      intro v
      simp [u,Normal.diag_ht]) c
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < η / 2 / M :=
      (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ,⟨hq,hb',hk⟩,hd,hδ⟩ := ((upper_ties hp hb ht u hu).and
      (h2.and self_mem_nhdsWithin)).exists
    have hδ' : 0 < δ := hδ
    rw [lt_div_iff₀ hM] at hd
    have h3 := ih _ (hk.trans_eq hcard) (upper_limit hR hx u z b hδ') hq hb' (half_pos hη) rfl
    filter_upwards [h1,h3] with t h4 h5
    have h6 := (abs_le.mp (h4 δ hδ')).2
    linarith

/-- A table of sites in a bounded box and off the diagonals. -/
def Scattered (κ Λ : ℝ) (R : ℕ) (x : Fin n → Site) : Prop :=
  (∀ k, ‖x k‖ ≤ Λ * R) ∧ ∀ k l, k ≠ l → κ * R ≤ dist (x k) (x l)

/-- The planar lower bound is uniform on arbitrary separated tables. -/
theorem scattered_planar (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (c : Fin n → Bool) (κ Λ : ℝ)
    (hc : (Finset.univ.filter fun k => c k = true).card =
      (Finset.univ.filter fun k => c k = false).card) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Scattered κ Λ R x →
      r ≤ Circle.word i j ν R (Duration.direction j ∘ c) x Finset.univ ∅ := by
  let L := 2 * |Λ| + 1
  have hL : 0 < L := by positivity
  let r := (4 * L)⁻¹ ^ (n / 2)
  have hr : 0 < r := by positivity
  refine ⟨(√2) ^ n * (r / 2),by positivity,?_⟩
  rw [eventually_atTop]
  by_contra! hn
  choose R hR x hx hs using fun t : ℕ => hn (t+1)
  let y (t : ℕ) (k : Fin n) := point (R t) (x t k)
  have hy (t) : y t ∈ separated n κ (2 * |Λ|) ∅ := by
    have ht : 1 ≤ R t := Nat.le_trans (by omega : 1 ≤ t+1) (hR t)
    have ht' : (0:ℝ) < R t := by exact_mod_cast ht
    refine ⟨fun k => Tensor.norm_le_of_apply (abs_nonneg _) fun a => ?_,fun k l hkl => ?_,by simp⟩
    · simp only [y,Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ ht']
      exact (coord_le _ _).trans (((hx t).1 k).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) ht'.le))
    · have h1 := norm_site_le ht (x t k - x t l)
      rw [← dist_eq_norm,Tensor.point_sub] at h1
      exact le_of_mul_le_mul_right (((hx t).2 k l hkl).trans h1) ht'
  obtain ⟨p,hp,ψ,hψ,h1⟩ := (separated_compact n κ _ ∅).tendsto_subseq hy
  have hr' : Tendsto R atTop atTop := tendsto_atTop_mono (fun t => (Nat.le_succ t).trans (hR t)) tendsto_id
  have ht : Tendsto (fun t => R (ψ t)) atTop atTop := hr'.comp hψ.tendsto_atTop
  have hp' : Function.Injective p := by
    intro k l he
    by_contra hkl
    have := hp.2.1 k l hkl
    rw [he,sub_self,norm_zero] at this
    exact hκ.not_ge this
  have h2 := balanced_margin (x := fun t => x (ψ t)) h hij hf c hc hL ht
    (fun k => tendsto_pi_nhds.mp h1 k) hp' (fun k => (hp.1 k).trans_lt (lt_add_one _)) (half_pos hr)
  obtain ⟨t,h3⟩ := h2.exists
  have h4 := hs (ψ t)
  rw [planar_row hij] at h4
  have h5 := lt_of_mul_lt_mul_left h4 (by positivity)
  change r - r / 2 ≤ _ at h3
  linarith

/-- The lower bound for fixed nondegenerate null directions off all diagonals. -/
theorem scattered_floor (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (n : ℕ) (f : Fin n → Fin N → ℝ) (κ Λ : ℝ) (hn : Even n) (hκ : 0 < κ)
    (hf' : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < Circle.skew i (f k) (f l)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Scattered κ Λ R x →
      r ≤ Circle.word i j ν R f x Finset.univ ∅ := by
  obtain ⟨c,hc⟩ := balanced_exists hn
  obtain ⟨r,hr,hr'⟩ := scattered_planar h hij hf c κ Λ hc hκ
  obtain ⟨C,hC,hC'⟩ := compare_ordinary h hij hf' hpos
  refine ⟨C * r,mul_pos hC hr,?_⟩
  filter_upwards [hr'] with R hR x hx
  exact (mul_le_mul_of_nonneg_left (hR x hx) hC.le).trans (hC' c x _ R)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
