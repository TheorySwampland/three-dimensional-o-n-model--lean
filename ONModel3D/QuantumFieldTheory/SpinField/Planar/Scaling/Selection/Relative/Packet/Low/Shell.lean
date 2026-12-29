module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Growth
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare a row of power covariances with its values on a sphere.
Inside, the row exceeds the constant sphere value by a fixed part of
the volume. One of many disjoint shells has few sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Filter Finset
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology Classical

structure Sphere (c : Site → ℝ) (g : ℕ → Site → ℝ) (d ζ : ℝ) : Prop where
  tail : Tendsto (fun i => radius (embed i)^(2*d) * c i) cofinite (𝓝 ζ)
  decay : ∃ C ≥ (0:ℝ), ∀ i, |c i| ≤ C * (1+‖i‖)^(-(2*d))
  balance : Tendsto (fun M => ∑ i ∈ box (8*M), (c i - g M i)) atTop (𝓝 0)
  outside : ∃ P ≥ (0:ℝ), ∀ (M n : ℕ) (i : Site), n ≤ M →
    2*((M:ℝ)+1) + 2*((n:ℝ)+1) < radius (embed i) → |c i - g M i| ≤ P / ((n:ℝ)+1)^4
  inside : ∀ (κ : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (i : Site), M ≤ κ*n →
    2*((n:ℝ)+1) + radius (embed i) ≤ 2*((M:ℝ)+1) →
      g M i ≤ (ζ+ε) * (2*((M:ℝ)+1))^(-(2*d))
  shell : ∃ B ≥ (0:ℝ), ∀ᶠ M : ℕ in atTop, ∀ (D : ℕ) (V : Finset Site), V ⊆ box D →
    |∑ i ∈ V, g M i| ≤ B * (M:ℝ)^(-d) * Real.sqrt (V.card * ∑ k ∈ box (2*D), |c k|)

variable {c : Site → ℝ} {g : ℕ → Site → ℝ} {d ζ : ℝ}

theorem norm_radius (i : Site) : ‖i‖ ≤ radius (embed i) ∧ radius (embed i) ≤ 2*‖i‖ :=
  ⟨(embed_norm i).symm.le.trans (Collision.norm_le_radius _),
    (Collision.Ring.radius_le_two_norm _).trans_eq (by rw [embed_norm])⟩

theorem Sphere.inner (h : Sphere c g d ζ) (h₁ : 1 ≤ d) (h₂ : d < 3/2) (hζ : 0 < ζ) (κ : ℕ) :
    ∃ E ≥ (0:ℝ), ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, M ≤ κ*n → 2*n ≤ M →
      ζ/80 * (M:ℝ)^(3-2*d) - E ≤
        ∑ i ∈ (box (8*M)).filter (fun i => 2*((n:ℝ)+1) + radius (embed i) ≤ 2*((M:ℝ)+1)),
          (c i - g M i) := by
  obtain ⟨C,hC,hc⟩ := h.decay
  let ε := ζ/1000
  have hε : 0 < ε := by positivity
  have ht := h.tail.eventually (lt_mem_nhds (show ζ-ε < ζ by linarith only [hε]))
  let V := (eventually_cofinite.mp ht).toFinset
  have hv {i : Site} (hi : i ∉ V) : ζ-ε < radius (embed i)^(2*d) * c i := by
    simpa only [V,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] using hi
  have hz : 0 < ζ-ε := by unfold ε; linarith only [hζ]
  refine ⟨V.card*(C+8*ζ),by positivity,?_⟩
  filter_upwards [h.inside κ ε hε,eventually_ge_atTop 1] with M hM hM₁ n hn hn'
  let R := 2*((M:ℝ)+1)
  let T := R^(-(2*d))
  let U := (box (8*M)).filter (fun i => 2*((n:ℝ)+1) + radius (embed i) ≤ R)
  let H := box (M/2) \ V
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM₁
  have hnR : 2*(n:ℝ) ≤ M := by exact_mod_cast hn'
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := Real.rpow_pos_of_pos hR _
  have hT₁ : T ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by unfold R; linarith only [hm]) (by linarith only [h₁])
  have hg (i) (hi : i ∈ U) : g M i ≤ (ζ+ε)*T := hM n i hn (mem_filter.mp hi).2
  have hrow (i) : -C ≤ c i := by
    have h₃ : (1+‖i‖)^(-(2*d)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (norm_nonneg i)) (by linarith only [h₁])
    have h₄ := (hc i).trans (mul_le_of_le_one_right hC h₃)
    linarith only [(abs_le.mp h₄).1]
  have hpow {i : Site} (hi : i ∉ V) {t : ℝ} (ht : 0 < t) (hr : radius (embed i) ≤ t) :
      (ζ-ε)*t^(-(2*d)) ≤ c i := by
    have h₃ := hv hi
    have h₄ : 0 ≤ radius (embed i) := Real.sqrt_nonneg _
    have h₅ : 0 < radius (embed i)^(2*d) := by
      by_contra h₆
      have := le_antisymm (not_lt.mp h₆) (Real.rpow_nonneg h₄ _)
      rw [this,zero_mul] at h₃
      exact h₃.not_gt hz
    have h₆ : 0 < c i := (mul_pos_iff_of_pos_left h₅).mp (hz.trans h₃)
    have h₇ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h₄ hr (by linarith only [h₁] : 0 ≤ 2*d)) h₆.le
    rw [Real.rpow_neg ht.le,← div_eq_mul_inv,div_le_iff₀' (Real.rpow_pos_of_pos ht _)]
    exact h₃.le.trans h₇
  have hU {i} (hi : i ∈ U) : radius (embed i) ≤ R := by
    have := (mem_filter.mp hi).2
    linarith only [this,Nat.cast_nonneg (α := ℝ) n]
  have hH : H ⊆ U := by
    intro i hi
    have h₃ := Critical.mem_box_norm.mp (mem_sdiff.mp hi).1
    have h₄ : ((M/2:ℕ):ℝ) ≤ (M:ℝ)/2 := Nat.cast_div_le
    refine mem_filter.mpr ⟨Critical.mem_box_norm.mpr ?_,?_⟩
    · push_cast
      linarith only [h₃,h₄,hm]
    unfold R
    linarith only [(norm_radius i).2,h₃,h₄,hnR]
  let q (i : Site) := (if i ∈ V then -(C+5*ζ) else 0) + (if i ∈ H then 3*ζ*T else 0) - 2*ζ/1000*T*1 -
    (if i ∈ H then ζ/100*T else 0)
  have hq : ∀ i ∈ U, q i ≤ c i - g M i := by
    intro i hi
    have hg' := hg i hi
    have hζT : 0 ≤ ζ*T := by positivity
    have hTζ : ζ*T ≤ ζ := mul_le_of_le_one_right hζ.le hT₁
    by_cases hiv : i ∈ V
    · have hih : i ∉ H := fun hh => (mem_sdiff.mp hh).2 hiv
      simp only [q,ite_eq_left hiv,ite_eq_right hih]
      have := hrow i
      unfold ε at hg'
      nlinarith only [hg',this,hζT,hTζ]
    simp only [q,ite_eq_right hiv]
    by_cases hih : i ∈ H
    · simp only [ite_eq_left hih]
      have h₃ := Critical.mem_box_norm.mp (mem_sdiff.mp hih).1
      have h₄ : ((M/2:ℕ):ℝ) ≤ (M:ℝ)/2 := Nat.cast_div_le
      have h₅ := hpow hiv (t := R/2) (half_pos hR) (by
        unfold R
        linarith only [(norm_radius i).2,h₃,h₄])
      have h₆ : 4*T ≤ (R/2)^(-(2*d)) := by
        rw [Real.div_rpow hR.le zero_le_two,le_div_iff₀ (Real.rpow_pos_of_pos two_pos _),
          mul_right_comm]
        refine mul_le_of_le_one_left hT.le ?_
        have : (2:ℝ)^(-(2*d)) ≤ 2^(-(2:ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [h₁])
        have h₈ : (2:ℝ)^(-(2:ℝ)) = 1/4 := by
          rw [Real.rpow_neg zero_le_two,Real.rpow_ofNat]
          norm_num
        rw [h₈] at this
        linarith only [this]
      have h₇ := (mul_le_mul_of_nonneg_left h₆ hz.le).trans h₅
      unfold ε at h₇ hg'
      linarith only [h₇,hg',hζT]
    simp only [ite_eq_right hih]
    have h₅ := hpow hiv hR (hU hi)
    change (ζ-ε)*T ≤ c i at h₅
    unfold ε at h₅ hg'
    linarith only [h₅,hg']
  refine le_trans ?_ (sum_le_sum hq)
  have hcU : (U.card:ℝ) ≤ 1000*(M:ℝ)^3 := by
    have hs : U ⊆ box (4*M) := fun i hi => Critical.mem_box_norm.mpr (by
      push_cast
      have := (norm_radius i).1.trans (hU hi)
      unfold R at this
      linarith only [this,hm])
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [box_card]
    push_cast
    refine (pow_le_pow_left₀ (by positivity)
      (show 2*(4*(M:ℝ))+1 ≤ 10*M by linarith only [hm]) 3).trans_eq ?_
    ring
  have hcH : (M:ℝ)^3 - V.card ≤ (H.card:ℝ) := by
    have hs : (M:ℝ)^3 ≤ ((box (M/2)).card:ℝ) := by
      rw [box_card]
      exact_mod_cast Nat.pow_le_pow_left (show M ≤ 2*(M/2)+1 by omega) 3
    have hs' : ((box (M/2)).card:ℝ) ≤ H.card + V.card := by
      exact_mod_cast (card_le_card (show box (M/2) ⊆ H ∪ V from fun i hi => by
        by_cases hiv : i ∈ V
        · exact mem_union_right _ hiv
        exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hiv⟩))).trans (card_union_le _ _)
    linarith only [hs,hs']
  have hsum : ∑ i ∈ U, q i = -(((U.filter (· ∈ V)).card:ℝ)*(C+5*ζ)) + H.card*(3*ζ*T) -
      U.card*(2*ζ/1000*T) - H.card*(ζ/100*T) := by
    simp only [q,sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      show U.filter (· ∈ H) = H from by
        ext i
        simp only [mem_filter]
        exact ⟨fun hi => hi.2,fun hi => ⟨hH hi,hi⟩⟩]
    ring
  rw [hsum]
  have hcV : ((U.filter (· ∈ V)).card:ℝ) ≤ V.card :=
    Nat.cast_le.mpr (card_le_card fun i hi => (mem_filter.mp hi).2)
  have hM₃ : ζ/80*(M:ℝ)^(3-2*d) ≤ (9/10)*ζ*((M:ℝ)^3*T) := by
    have hm₀ : 0 < (M:ℝ) := zero_lt_one.trans_le hm
    have h₃ : (1/64)*(M:ℝ)^(-(2*d)) ≤ T := by
      have h₄ : (4*(M:ℝ))^(-(2*d)) ≤ T :=
        Real.rpow_le_rpow_of_nonpos hR (by unfold R; linarith only [hm]) (by linarith only [h₁])
      refine le_trans ?_ h₄
      rw [Real.mul_rpow (by norm_num) hm₀.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm₀.le _)
      have : (4:ℝ)^(-(3:ℝ)) ≤ 4^(-(2*d)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h₂])
      have h₈ : (4:ℝ)^(-(3:ℝ)) = 1/64 := by
        rw [Real.rpow_neg (by norm_num),Real.rpow_ofNat]
        norm_num
      rwa [h₈] at this
    have h₄ : (M:ℝ)^(3-2*d) = (M:ℝ)^3*(M:ℝ)^(-(2*d)) := by
      rw [sub_eq_add_neg,Real.rpow_add hm₀,Real.rpow_ofNat]
    rw [h₄]
    have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (9/10)*ζ*(M:ℝ)^3 by positivity)
    have h₆ : 0 ≤ ζ*((M:ℝ)^3*(M:ℝ)^(-(2*d))) := by positivity
    linarith only [h₅,h₆]
  have hv₀ : (0:ℝ) ≤ V.card := Nat.cast_nonneg _
  have e₁ := mul_le_mul_of_nonneg_right hcV (show 0 ≤ C+5*ζ by positivity)
  have e₂ := mul_le_mul_of_nonneg_right hcU (show 0 ≤ 2*ζ/1000*T by positivity)
  have e₃ := mul_le_mul_of_nonneg_right hcH (show 0 ≤ (3-1/100)*ζ*T by positivity)
  have e₄ := mul_le_mul_of_nonneg_left hT₁ (show 0 ≤ (V.card:ℝ)*ζ by positivity)
  have e₅ : 0 ≤ ζ*((M:ℝ)^3*T) := by positivity
  have e₆ : 0 ≤ (V.card:ℝ)*ζ := by positivity
  linarith only [e₁,e₂,e₃,e₄,e₅,e₆,hM₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
