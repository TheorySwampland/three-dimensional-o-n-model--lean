module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Small
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The difference between a reading and its lateral translate disappears
from normalized lateral averages: only two rows of translates remain, and
distant translates decorrelate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement (Invariant)
open Slab
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {B r s n : ℕ} {t j : Fin 3} {δ : ℝ} {X Y : C(Ω,ℝ)}

private theorem overlap_pair (hν : IsFreeBoundaryState betaChi ν) (X : C(Ω,ℝ)) (a b : Site) :
    (∫ σ, X (move a σ) * X (move b σ) ∂ν.toMeasure) = overlapOf ν X (b-a) := by
  have hp := (Threshold.state_of_free hν).stationary a
  have h := integral_map hp.aemeasurable (X * X.comp (move (b-a))).continuous.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hp.map_eq] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h.symm
  change X (move a σ) * X (move b σ) = X (move a σ) * X (move (b-a) (move a σ))
  rw [move_move,add_sub_cancel]

private theorem overlap_far (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hX : Regular ν B r X) (hδ : 0 < δ) :
    ∃ Z : ℕ, ∀ a : Site, (∃ j, (Z:ℤ) ≤ |a j|) → |overlapOf ν X a| ≤ δ := by
  obtain ⟨ε,C,k,hε,hC,hk,hd⟩ := overlap_decay hν hB
  obtain ⟨R,hR,hr⟩ := (hd.and (eventually_ge_atTop r)).exists
  have hX' : Regular ν B R X := ⟨hX.reads.mono (by exact_mod_cast Critical.Cut.box_subset hr),hX.invariant,hX.centered,hX.grows⟩
  have h₁ : Tendsto (fun h : ℕ => C * (((R:ℝ)/h)^(1+ε))^2) atTop (𝓝 0) := by
    have h := ((((tendsto_const_div_atTop_nhds_zero_nat (R:ℝ)).rpow_const (p := 1+ε) (.inr (by positivity))).pow 2).const_mul C)
    rwa [Real.zero_rpow (by positivity),zero_pow two_ne_zero,mul_zero] at h
  obtain ⟨h,hh,hh'⟩ := ((h₁.eventually (ge_mem_nhds hδ)).and (eventually_ge_atTop (k*R))).exists
  refine ⟨2*h,fun a ha => ?_⟩
  obtain ⟨j,hj⟩ := ha
  exact (hR X hX' a j h hh' (by exact_mod_cast hj)).trans hh

/-- Mean over a row of translates. -/
private noncomputable def row (j : Fin 3) (s n : ℕ) (X : C(Ω,ℝ)) : C(Ω,ℝ) :=
  (2*n+1:ℝ)⁻¹ • ∑ q ∈ Icc (-(n:ℤ)) n, X.comp (move (Pi.single j (s*q)))

private theorem overlap_le (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) (a : Site) : |overlapOf ν X a| ≤ ‖X‖^2 := by
  have h := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := fun σ => X σ * X (move a σ)) (C := ‖X‖^2)
    (.of_forall fun σ => by
      rw [norm_mul,sq]
      exact mul_le_mul (X.norm_coe_le_norm _) (X.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  rwa [probReal_univ,mul_one] at h

private theorem row_vanish (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hX : Regular ν B r X) (j : Fin 3)
    (hs : 1 ≤ s) (hδ : 0 < δ) : ∀ᶠ n in atTop, size ν (row j s n X) ≤ δ := by
  obtain ⟨Z,hZ⟩ := overlap_far hν hB hX (δ := δ^2/2) (by positivity)
  let V := ‖X‖^2 * (2*Z+1)
  have h₁ : Tendsto (fun n : ℕ => V / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat V
  filter_upwards [h₁.eventually (ge_mem_nhds (show 0 < δ^2/2 by positivity)),eventually_ge_atTop 1] with n hn hn₁
  let N : ℝ := 2*n+1
  have hN : 0 < N := by positivity
  have hnN : (n:ℝ) ≤ N := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this]
  let W := Icc (-(n:ℤ)) n
  let Y (q : ℤ) := X.comp (move (Pi.single j (s*q)))
  have hcard : (W.card:ℝ) = N := by
    have hc : W.card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [hc]
    push_cast
    rfl
  have hi (p q : ℤ) : Integrable (fun σ => Y p σ * Y q σ) ν.toMeasure := integrable_map (Y p * Y q) ν
  have entry (p q : ℤ) : (∫ σ, Y p σ * Y q σ ∂ν.toMeasure) ≤ δ^2/2 + if q ∈ Icc (p-Z) (p+Z) then ‖X‖^2 else 0 := by
    refine (overlap_pair hν X _ _).trans_le ?_
    by_cases hq : q ∈ Icc (p-Z) (p+Z)
    · rw [ite_eq_left hq]
      exact ((le_abs_self _).trans (overlap_le ν X _)).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hq,add_zero]
      refine (le_abs_self _).trans (hZ _ ⟨j,?_⟩)
      rw [Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_same,← mul_sub,abs_mul,Nat.abs_cast]
      have h₂ : (Z:ℤ) ≤ |q-p| := by
        rw [mem_Icc,not_and_or] at hq
        rcases le_total 0 (q-p) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_nonpos h]; omega
      exact h₂.trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hs))
  have line (p : ℤ) : ∑ q ∈ W, (∫ σ, Y p σ * Y q σ ∂ν.toMeasure) ≤ N * (δ^2/2) + V := by
    refine (sum_le_sum fun q _ => entry p q).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hcard,← sum_filter,sum_const,nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : (W.filter fun q => q ∈ Icc (p-Z) (p+Z)).card ≤ 2*Z+1 := by
      refine (card_le_card (t := Icc (p-Z) (p+Z)) fun q hq => (mem_filter.mp hq).2).trans ?_
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  refine Real.sqrt_le_iff.mpr ⟨hδ.le,?_⟩
  have e : (∫ σ, row j s n X σ^2 ∂ν.toMeasure) = N⁻¹^2 * ∑ p ∈ W, ∑ q ∈ W, ∫ σ, Y p σ * Y q σ ∂ν.toMeasure := by
    have hp (σ : Ω) : row j s n X σ^2 = N⁻¹^2 * ∑ p ∈ W, ∑ q ∈ W, Y p σ * Y q σ := by
      have h₀ : row j s n X σ = N⁻¹ * ∑ p ∈ W, Y p σ := by
        simp only [row,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,Y,N,W]
      rw [h₀,mul_pow,sq (∑ p ∈ W, Y p σ),sum_mul_sum]
    simp only [hp]
    rw [integral_const_mul,integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
    exact congrArg _ (sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => hi p q)
  rw [e]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => line p) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,hcard]
  have h₃ : N⁻¹^2 * (N * (N*(δ^2/2) + V)) = δ^2/2 + V/N := by field_simp
  rw [h₃]
  have h₄ : V/N ≤ V/n := div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn₁) hnN
  linarith only [hn,h₄]

private theorem telescope {G : Type*} [AddCommGroup G] (f : ℤ → G) (n : ℕ) :
    ∑ p ∈ Icc (-(n:ℤ)) n, (f (p+1) - f p) = f (n+1) - f (-n) := by
  have hi : Function.Injective fun i : ℕ => (i:ℤ)-n := fun a b h => by
    change (a:ℤ)-n = b-n at h
    omega
  have he : Icc (-(n:ℤ)) n = (range (2*n+1)).map ⟨_,hi⟩ := by
    ext x
    simp only [mem_Icc,Finset.mem_map,mem_range,Function.Embedding.coeFn_mk]
    exact ⟨fun h => ⟨(x+n).toNat,by omega,by omega⟩,by rintro ⟨i,hi,rfl⟩; omega⟩
  have h := sum_range_sub (fun i : ℕ => f ((i:ℤ)-n)) (2*n+1)
  rw [he,sum_map]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (h.trans ?_)
  · change f ((i:ℤ)-n+1) - f ((i:ℤ)-n) = f (((i+1 : ℕ):ℤ)-n) - f ((i:ℤ)-n)
    rw [show ((i+1 : ℕ):ℤ)-n = (i:ℤ)-n+1 by push_cast; ring]
  · rw [show ((2*n+1 : ℕ):ℤ)-n = n+1 by push_cast; ring,Nat.cast_zero,zero_sub]

private theorem shift_first (t : Fin 3) (s n : ℕ) (X : C(Ω,ℝ)) :
    lateral t s n (X.comp (move (Pi.single (t+1) (s:ℤ))) - X) =
      (row (t+2) s n X).comp (move (Pi.single (t+1) (s*(n+1)))) - (row (t+2) s n X).comp (move (Pi.single (t+1) (s*(-n)))) := by
  ext σ
  let g (p q : ℤ) := X (move (sideways t s (p,q)) σ)
  have h₁ (p q : ℤ) : X (move (Pi.single (t+1) (s:ℤ)) (move (sideways t s (p,q)) σ)) = g (p+1) q := by
    rw [move_move]
    refine congrArg (fun a => X (move a σ)) ?_
    simp only [sideways,mul_add,mul_one,Pi.single_add]
    abel
  simp only [lateral,row,window,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.comp_apply,move_move,smul_eq_mul,← mul_sub,← sum_sub_distrib,sum_product_right]
  refine congrArg _ (sum_congr rfl fun q _ => Eq.trans (sum_congr rfl fun p _ => ?_) (telescope (g · q) n))
  rw [← h₁ p q,move_move]

private theorem shift_second (t : Fin 3) (s n : ℕ) (X : C(Ω,ℝ)) :
    lateral t s n (X.comp (move (Pi.single (t+2) (s:ℤ))) - X) =
      (row (t+1) s n X).comp (move (Pi.single (t+2) (s*(n+1)))) - (row (t+1) s n X).comp (move (Pi.single (t+2) (s*(-n)))) := by
  ext σ
  let g (p q : ℤ) := X (move (sideways t s (p,q)) σ)
  have h₁ (p q : ℤ) : X (move (Pi.single (t+2) (s:ℤ)) (move (sideways t s (p,q)) σ)) = g p (q+1) := by
    rw [move_move]
    refine congrArg (fun a => X (move a σ)) ?_
    simp only [sideways,mul_add,mul_one,Pi.single_add]
    abel
  simp only [lateral,row,window,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.comp_apply,move_move,smul_eq_mul,← mul_sub,← sum_sub_distrib,sum_product]
  refine congrArg _ (sum_congr rfl fun p _ => Eq.trans (sum_congr rfl fun q _ => ?_) ((telescope (g p) n).trans ?_))
  · rw [← h₁ p q,move_move]
  · simp only [g,sideways]
    rw [add_comm (Pi.single (t+1) _),add_comm (Pi.single (t+1) _)]

/-- Translates by one lateral period agree on lateral averages. -/
theorem translate_small (hν : IsFreeBoundaryState betaChi ν) {F : Finset Site} (hY : DependsOn Y (F : Set Site))
    (hi : Invariant Y) (hs : 1 ≤ s) (hδ : 0 < δ) {v : Site}
    (hv : v = Pi.single (t+1) (s:ℤ) ∨ v = Pi.single (t+2) (s:ℤ)) : Small ν t s δ (Y.comp (move v) - Y) := by
  obtain ⟨r,hr⟩ := (eventually_subset_box F).exists
  let B := ⌈‖Y‖⌉₊+1
  have hg : Grows ν B Y := by
    intro k hk
    have h₁ : (∫ σ, |Y σ|^k ∂ν.toMeasure) ≤ ((B:ℕ):ℝ)^k := by
      have h := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := fun σ => |Y σ|^k) (C := ((B:ℕ):ℝ)^k)
        (.of_forall fun σ => by
          rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          refine pow_le_pow_left₀ (abs_nonneg _) ((Y.norm_coe_le_norm σ).trans ((Nat.le_ceil _).trans ?_)) k
          exact_mod_cast Nat.le_succ _)
      rw [probReal_univ,mul_one] at h
      exact (le_abs_self _).trans h
    have hB : 1 ≤ B := Nat.le_add_left ..
    refine h₁.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (show ((B:ℕ):ℝ) ≤ ((B*k : ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_right B hk) k).trans ?_)
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos hB hk) (Nat.le_mul_of_pos_left k hB)
  let X := centre ν Y
  have hX : Regular ν (2*B) r X := ⟨centre_reads (hY.mono (by exact_mod_cast hr)),centre_invariant hi,centre_mean ν Y,
    centre_grows (Nat.le_add_left ..) hg⟩
  have he : centre ν (Y.comp (move v) - Y) = X.comp (move v) - X := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ Y,centre_add,centre_smul,centre_move hν,neg_one_smul,← sub_eq_add_neg]
  have key {j : Fin 3} {a b : ℕ → Site} (h : ∀ n, lateral t s n (X.comp (move v) - X) =
      (row j s n X).comp (move (a n)) - (row j s n X).comp (move (b n))) : Small ν t s δ (Y.comp (move v) - Y) := by
    filter_upwards [row_vanish hν (show 1 ≤ 2*B by omega) hX j hs (half_pos hδ)] with n hn
    rw [he,h,sub_eq_add_neg,← neg_one_smul ℝ ((row j s n X).comp (move (b n)))]
    refine (size_add ..).trans ?_
    rw [size_smul,size_move hν,size_move hν,abs_neg,abs_one,one_mul]
    linarith only [hn]
  rcases hv with rfl | rfl
  · exact key (shift_first t s · X)
  · exact key (shift_second t s · X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
