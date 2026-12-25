module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Balance

/-! The constant term in the polynomial of optional magnetic labels, nullcone/diagram.md
(3). Compactness makes the planar lower bound uniform on separated configurations. Positive
products of directions transfer the bound to arbitrary null labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {κ Λ : ℝ} {R : ℕ → ℕ} {x : ℕ → Fin n → Site}

open Selector
open Selector.Circle (skew)
open Duration (direction planar_eq signedAtom)
open Metric

/-- Rescaled loose tables have a subsequence converging to points with distinct shadows. -/
theorem loose_subseq (hκ : 0 < κ) (hR : ∀ t, 1 ≤ R t) (hx : ∀ t, Circle.Loose κ Λ (R t) (x t)) :
    ∃ (p : Fin n → Space) (ψ : ℕ → ℕ), StrictMono ψ ∧ Circle.Apart p ∧
      ∀ k, Tendsto (fun t => point (R (ψ t)) (x (ψ t) k)) atTop (𝓝 (p k)) := by
  have hr (t) : (0:ℝ) < R t := by exact_mod_cast hR t
  let y (t : ℕ) (k : Fin n) := point (R t) (x t k)
  have hb (t : ℕ) : y t ∈ closedBall (0 : Fin n → Space) (2 * |Λ|) := by
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
    refine fun k => Tensor.norm_le_of_apply (abs_nonneg _) fun a => ?_
    simp only [y,Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ (hr t)]
    exact (coord_le _ _).trans (((hx t).1 k).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hr t).le))
  obtain ⟨p,_,ψ,hψ,hp⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have h1 (k) : Tendsto (fun t => point (R (ψ t)) (x (ψ t) k)) atTop (𝓝 (p k)) :=
    tendsto_pi_nhds.mp hp k
  refine ⟨p,ψ,hψ,fun k l hkl a => ?_,h1⟩
  have h2 (k) : Tendsto (fun t => point (R (ψ t)) (x (ψ t) k) a) atTop (𝓝 (p k a)) :=
    ((EuclideanSpace.proj a).continuous.tendsto _).comp (h1 k)
  have h3 : κ ≤ |p k a - p l a| := ge_of_tendsto' ((h2 k).sub (h2 l)).abs fun t => by
    rw [Tensor.point_apply,Tensor.point_apply,← sub_div,abs_div,Nat.abs_cast,le_div_iff₀ (hr _)]
    exact (hx _).2 k l hkl a
  exact sub_ne_zero.mp (abs_pos.mp (hκ.trans_le h3))

theorem planar_row (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N))
    (c : Fin n → Bool) (x : Fin n → Site) (R : ℕ) :
    Circle.word i j ν R (direction j ∘ c) x Finset.univ ∅ =
      (√2) ^ n * mean i j ν R (row (fun k => (false,c k)) x) := by
  rw [planar_eq hij ν _ _ _ (Finset.empty_subset _),Finset.sdiff_empty,Finset.card_univ,
    Fintype.card_fin,row,List.ofFn_eq_map]
  have h1 : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr fun k => by simp
  rw [mean_perm (h1.map (signedAtom c x ∅))]
  congr 2

/-- The lower bound is uniform in the sites for each balanced choice of signs. -/
theorem planar_floor (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (c : Fin n → Bool) (κ Λ : ℝ)
    (hc : (Finset.univ.filter fun k => c k = true).card =
      (Finset.univ.filter fun k => c k = false).card) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Circle.Loose κ Λ R x →
      r ≤ Circle.word i j ν R (direction j ∘ c) x Finset.univ ∅ := by
  simp only [eventually_atTop]
  by_contra! hn
  have hbad (t : ℕ) := hn ((√2) ^ n * (1 / ((t+1:ℕ) : ℝ))) (by positivity) (t+1)
  choose R hR x hx hbad using hbad
  obtain ⟨p,ψ,hψ,hp,h1⟩ := loose_subseq hκ (fun t => Nat.le_trans (by omega : 1 ≤ t + 1) (hR t)) hx
  have hr : Tendsto R atTop atTop := tendsto_atTop_mono (fun t => (Nat.le_succ t).trans (hR t)) tendsto_id
  have ht : Tendsto (fun t => R (ψ t)) atTop atTop := hr.comp hψ.tendsto_atTop
  have ha (k l) (hkl : k ≠ l) := hp k l hkl 0
  obtain ⟨r,hr,hr'⟩ := plain_positive h hij hf ha hc
  have h2 := row_corner_limit h hij hf ha ht h1 c
  have h3 := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp
    (tendsto_atTop_mono (fun t => Nat.le_succ (ψ t)) hψ.tendsto_atTop)
  obtain ⟨t,h4,h5,h6⟩ := ((ht.eventually hr').and
    ((h2.eventually_const_lt (neg_neg_of_pos (half_pos hr))).and (h3.eventually_lt_const (half_pos hr)))).exists
  have h7 := hbad (ψ t)
  rw [planar_row hij] at h7
  have h8 := lt_of_mul_lt_mul_left h7 (by positivity)
  rw [plain_all] at h4
  simp only [Function.comp_apply] at h6
  linarith

/-- The lower bound of `Selector.Circle.Low`. -/
theorem ordinary_floor (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (n : ℕ) (f : Fin n → Fin N → ℝ) (κ Λ : ℝ) (hn : Even n) (hκ : 0 < κ)
    (hf' : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < skew i (f k) (f l)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Circle.Loose κ Λ R x →
      r ≤ Circle.word i j ν R f x Finset.univ ∅ := by
  obtain ⟨c,hc⟩ := balanced_exists hn
  obtain ⟨r,hr,hr'⟩ := planar_floor h hij hf c κ Λ hc hκ
  obtain ⟨C,hC,hC'⟩ := compare_ordinary h hij hf' hpos
  refine ⟨C * r,mul_pos hC hr,?_⟩
  filter_upwards [hr'] with R hR x hx
  exact (mul_le_mul_of_nonneg_left (hR x hx) hC.le).trans (hC' c x _ R)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
