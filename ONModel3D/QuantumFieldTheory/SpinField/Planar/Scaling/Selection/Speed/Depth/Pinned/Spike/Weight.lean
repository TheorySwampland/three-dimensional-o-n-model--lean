module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Rescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smooth sum of cell readings as a sum over cells with weights. The
weights lie between zero and one, vanish far away, and change slowly from
cell to cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain.Carrier (reading Quad place smooth node)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {n m L : ℕ} {e f : Site}

@[expose] noncomputable def weight (n : ℕ) (e : Site) : ℝ := (((box n).card:ℝ)^3)⁻¹ * (univ.filter fun i : Quad n => place i = e).card

theorem place_mem (i : Quad n) : place i ∈ box (4*n) := mem_box_iff.mpr fun j => by
  have h₁ := mem_box_iff.mp i.1.property j
  have h₂ := mem_box_iff.mp i.2.1.property j
  have h₃ := mem_box_iff.mp i.2.2.1.property j
  have h₄ := mem_box_iff.mp i.2.2.2.property j
  simp only [place,Pi.add_apply]
  push_cast
  omega

theorem weight_nonneg (n : ℕ) (e : Site) : 0 ≤ weight n e := by unfold weight; positivity

theorem weight_zero (h : e ∉ box (4*n)) : weight n e = 0 := by
  have : (univ.filter fun i : Quad n => place i = e) = ∅ := filter_eq_empty_iff.mpr fun i _ he => h (he ▸ place_mem i)
  rw [weight,this,card_empty,Nat.cast_zero,mul_zero]

private theorem side_pos (n : ℕ) : (0:ℝ) < (box n).card := Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_iff.mpr fun i => by simp⟩)

theorem weight_le_one (n : ℕ) (e : Site) : weight n e ≤ 1 := by
  have h : (univ.filter fun i : Quad n => place i = e).card ≤ (box n).card^3 := by
    refine (card_le_card_of_injOn (t := (univ : Finset (↥(box n) × ↥(box n) × ↥(box n)))) (fun i => (i.1,i.2.1,i.2.2.1)) (fun _ _ => mem_univ _) ?_).trans_eq ?_
    · intro i hi i' hi' he
      have h₁ := (mem_filter.mp (mem_coe.mp hi)).2
      have h₂ := (mem_filter.mp (mem_coe.mp hi')).2
      simp only [Prod.mk.injEq] at he
      obtain ⟨a₁,a₂,a₃⟩ := he
      refine Prod.ext a₁ (Prod.ext a₂ (Prod.ext a₃ (Subtype.ext ?_)))
      have h₃ := h₁.trans h₂.symm
      simp only [place,a₁,a₂,a₃] at h₃
      exact add_left_cancel h₃
    · rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
      ring
  have hp := side_pos n
  rw [weight,← div_eq_inv_mul,div_le_one (by positivity)]
  exact_mod_cast h

/-- The smooth sum minus its mean. -/
theorem smooth_sum (hν : IsFreeBoundaryState betaChi ν) (n m : ℕ) (σ : Ω) :
    smooth n m σ - ∫ τ, smooth n m τ ∂ν.toMeasure = ∑ e ∈ box (4*n), weight n e * item ν m e σ := by
  let c := (((box n).card:ℝ)^3)⁻¹
  let a := ∫ τ, reading m τ ∂ν.toMeasure
  have hl := level_local ν m
  have hr : Integrable (reading m) ν.toMeasure := by
    obtain ⟨K,hK⟩ := hl.bounded.2
    have hi : Integrable (level ν m) ν.toMeasure := Integrable.of_bound hl.bounded.1.aestronglyMeasurable K (.of_forall hK)
    refine (hi.add (integrable_const a)).congr (.of_forall fun τ => ?_)
    change reading m τ - a + a = reading m τ
    ring
  have hs (i : Quad n) : Integrable (fun τ => reading m (StatisticalMechanics.shift (cellAt m (place i)) τ)) ν.toMeasure ∧
      (∫ τ, reading m (StatisticalMechanics.shift (cellAt m (place i)) τ) ∂ν.toMeasure) = a := by
    have hp := (Threshold.state_of_free hν).stationary (cellAt m (place i))
    refine ⟨hp.integrable_comp_of_integrable hr,?_⟩
    have h := integral_map hp.aemeasurable (f := reading m) (by rw [hp.map_eq]; exact hr.aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  have h₁ : (∫ τ, smooth n m τ ∂ν.toMeasure) = ∑ _i : Quad n, c*a := by
    change (∫ τ, ∑ i : Quad n, c * reading m (StatisticalMechanics.shift (cellAt m (place i)) τ) ∂ν.toMeasure) = _
    rw [integral_finsetSum _ fun i _ => (hs i).1.const_mul c]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul,(hs i).2]
  have h₂ : smooth n m σ - (∫ τ, smooth n m τ ∂ν.toMeasure) = ∑ i : Quad n, c * item ν m (place i) σ := by
    rw [h₁]
    change (∑ i : Quad n, c * reading m (StatisticalMechanics.shift (cellAt m (place i)) σ)) - _ = _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [h₂,← sum_fiberwise_of_maps_to (t := box (4*n)) (g := place) fun i _ => place_mem i]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],sum_const,nsmul_eq_mul,weight]
  ring

private theorem weight_step (hL : 2*L ≤ 2*n+1) (hf : ∀ j, |f j - e j| ≤ L) : weight n e ≤ weight n f + 6*L/(2*n+1) := by
  let S := box n \ box (n-L)
  let A := univ.filter fun i : Quad n => place i = e
  let B := univ.filter fun i : Quad n => place i = f
  let G := A.filter fun i => i.2.2.2.val + (f-e) ∈ box n
  let H := A.filter fun i => ¬ i.2.2.2.val + (f-e) ∈ box n
  have h₁ : G.card ≤ B.card := by
    let t (i : Quad n) : Quad n := if h : i.2.2.2.val + (f-e) ∈ box n then (i.1,i.2.1,i.2.2.1,⟨_,h⟩) else i
    refine card_le_card_of_injOn t (fun i hi => ?_) fun i hi i' hi' he => ?_
    · obtain ⟨hi,hg⟩ := mem_filter.mp (mem_coe.mp hi)
      have hp := (mem_filter.mp hi).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      simp only [t,dite_eq_left hg,place] at hp ⊢
      rw [← add_assoc,hp]
      abel
    · obtain ⟨_,hg⟩ := mem_filter.mp (mem_coe.mp hi)
      obtain ⟨_,hg'⟩ := mem_filter.mp (mem_coe.mp hi')
      simp only [t,dite_eq_left hg,dite_eq_left hg',Prod.mk.injEq,Subtype.mk.injEq] at he
      obtain ⟨a₁,a₂,a₃,a₄⟩ := he
      exact Prod.ext a₁ (Prod.ext a₂ (Prod.ext a₃ (Subtype.ext (add_right_cancel a₄))))
  have h₂ : H.card ≤ (box n).card^2 * S.card := by
    refine (card_le_card_of_injOn (t := (univ : Finset ↥(box n)) ×ˢ (univ : Finset ↥(box n)) ×ˢ S) (fun i => (i.1,i.2.1,i.2.2.2.val))
      (fun i hi => ?_) fun i hi i' hi' he => ?_).trans_eq ?_
    · obtain ⟨_,hg⟩ := mem_filter.mp (mem_coe.mp hi)
      refine mem_coe.mpr (mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨i.2.2.2.property,fun h => hg (mem_box_iff.mpr fun j => ?_)⟩⟩⟩)
      have h₃ : -((n-L : ℕ):ℤ) ≤ i.2.2.2.val j ∧ i.2.2.2.val j ≤ (n-L : ℕ) := mem_box_iff.mp h j
      have h₄ := abs_le.mp (hf j)
      rw [Pi.add_apply,Pi.sub_apply]
      omega
    · have a₀ := (mem_filter.mp (mem_filter.mp (mem_coe.mp hi)).1).2.trans (mem_filter.mp (mem_filter.mp (mem_coe.mp hi')).1).2.symm
      simp only [Prod.mk.injEq] at he
      obtain ⟨a₁,a₂,a₃⟩ := he
      simp only [place,a₁,a₂,a₃] at a₀
      exact Prod.ext a₁ (Prod.ext a₂ (Prod.ext (Subtype.ext (add_left_cancel (add_right_cancel a₀))) (Subtype.ext a₃)))
    · rw [card_product,card_product,card_univ,Fintype.card_coe]
      ring
  have h₃ : A.card = G.card + H.card := (card_filter_add_card_filter_not _).symm
  let N : ℝ := 2*n+1
  have hN : 0 < N := by positivity
  have hbox : ((box n).card:ℝ) = N^3 := by rw [box_card]; push_cast; rfl
  have hS : (S.card:ℝ) ≤ 6*L*N^2 := by
    have h := card_sdiff_add_card_eq_card (Critical.Cut.box_subset (Nat.sub_le n L))
    have h' : (S.card:ℝ) + ((box (n-L)).card:ℝ) = N^3 := by rw [← hbox]; exact_mod_cast h
    have hq : N - 2*L ≤ 2*((n-L : ℕ):ℝ)+1 := by
      have : (n:ℝ) ≤ ((n-L : ℕ):ℝ) + L := by exact_mod_cast (show n ≤ n-L+L by omega)
      simp only [N]
      linarith only [this]
    have hL' : 2*(L:ℝ) ≤ N := by simp only [N]; exact_mod_cast hL
    have hc : (N-2*L)^3 ≤ ((box (n-L)).card:ℝ) := by
      rw [box_card]
      push_cast
      exact pow_le_pow_left₀ (by linarith only [hL']) hq 3
    have hL₀ : (0:ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith only [h',hc,mul_nonneg hL₀ hL₀,mul_nonneg (mul_nonneg hL₀ hL₀) (show 0 ≤ 3*N-2*L by linarith only [hL',hN]),hL₀,hN]
  have hAB : (A.card:ℝ) ≤ B.card + (N^3)^2 * (6*L*N^2) := by
    have h : (A.card:ℝ) ≤ B.card + ((box n).card:ℝ)^2 * S.card := by
      exact_mod_cast h₃.trans_le (add_le_add h₁ h₂)
    rw [hbox] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS (by positivity)))
  change (((box n).card:ℝ)^3)⁻¹ * (A.card:ℝ) ≤ (((box n).card:ℝ)^3)⁻¹ * (B.card:ℝ) + 6*L/N
  rw [hbox]
  refine (mul_le_mul_of_nonneg_left hAB (by positivity)).trans_eq ?_
  field_simp

/-- Weights of cells at distance at most L differ by at most 6L/N. -/
theorem weight_near (hL : 2*L ≤ 2*n+1) (hf : ∀ j, |f j - e j| ≤ L) : |weight n f - weight n e| ≤ 6*L/(2*n+1) := by
  have h₁ := weight_step hL hf
  have h₂ := weight_step (e := f) (f := e) hL fun j => by rw [abs_sub_comm]; exact hf j
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
