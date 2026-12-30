module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Covariance
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized average of a regular reading over translates in the two
directions across an axis has a mean square bounded uniformly in the
number of translates and in the size of the reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Slab
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {B : ℕ} {X : C(Ω,ℝ)}

/-- The point with coordinates s p in the two directions across t. -/
@[expose] def sideways (t : Fin 3) (s : ℕ) (p : ℤ × ℤ) : Site := Pi.single (t+1) (s*p.1) + Pi.single (t+2) (s*p.2)

@[expose] def window (n : ℕ) : Finset (ℤ × ℤ) := Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n

/-- Average over the square of side 2n+1, normalized for square means. -/
@[expose] noncomputable def lateral (t : Fin 3) (s n : ℕ) (X : C(Ω,ℝ)) : C(Ω,ℝ) :=
  (2*n+1:ℝ)⁻¹ • ∑ p ∈ window n, X.comp (move (sideways t s p))

private theorem distinct (t : Fin 3) : t+1 ≠ t+2 := by fin_cases t <;> decide

theorem sideways_first (t : Fin 3) (s : ℕ) (p : ℤ × ℤ) : sideways t s p (t+1) = s*p.1 := by
  simp [sideways,distinct t]

theorem sideways_second (t : Fin 3) (s : ℕ) (p : ℤ × ℤ) : sideways t s p (t+2) = s*p.2 := by
  simp [sideways,(distinct t).symm]

theorem sideways_sub (t : Fin 3) (s : ℕ) (p q : ℤ × ℤ) : sideways t s q - sideways t s p = sideways t s (q-p) := by
  funext i
  simp only [sideways,Pi.sub_apply,Pi.add_apply,Pi.single_apply,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> ring

private noncomputable def weight (ε : ℝ) (z : ℤ) : ℝ := (1+|(z:ℝ)|)^(-(1+ε))

private theorem weight_pos (ε : ℝ) (z : ℤ) : 0 < weight ε z := by unfold weight; positivity

private theorem summable_weight {ε : ℝ} (hε : 0 < ε) : Summable (weight ε) := by
  have h : Summable fun n : ℕ => ((n+1 : ℕ):ℝ)^(-(1+ε)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith only [hε]))
  refine Summable.of_nat_of_neg (h.congr fun n => ?_) (h.congr fun n => ?_)
  · simp only [weight,Int.cast_natCast,Nat.abs_cast]
    push_cast
    rw [add_comm]
  · simp only [weight,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
    push_cast
    rw [add_comm]

private theorem sum_weight {ε : ℝ} (hε : 0 < ε) (S : Finset ℤ) (c : ℤ) : ∑ z ∈ S, weight ε (z-c) ≤ ∑' z, weight ε z := by
  have h := (summable_weight hε).sum_le_tsum (S.map (Equiv.subRight c).toEmbedding) fun z _ => (weight_pos ε z).le
  rwa [sum_map] at h

/-- Product bound for the covariances across an axis. -/
private theorem covariance_bound (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) {M : ℕ} (hM : 1 ≤ M) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 ≤ A ∧ ∀ᶠ s : ℕ in atTop, ∀ X : C(Ω,ℝ), Regular ν B (M*s) X → ∀ (t : Fin 3) (p : ℤ × ℤ),
      |overlapOf ν X (sideways t s p)| ≤ A * (weight ε p.1 * weight ε p.2) := by
  obtain ⟨ε,C,k,hε,hC,hk,hd⟩ := overlap_decay hν hB
  let K : ℝ := 2*k*M
  let V : ℝ := ((B*2 : ℕ):ℝ)^(B*2)
  have hV : 0 ≤ V := by positivity
  have hK : 0 ≤ K := by positivity
  let A := C * ((6*M:ℝ)^(1+ε))^2 + V * ((1+K)^(1+ε))^2
  refine ⟨ε,A,hε,by positivity,?_⟩
  have hs : Tendsto (fun s : ℕ => M*s) atTop atTop := tendsto_id.const_mul_atTop' hM
  filter_upwards [hs.eventually hd,eventually_ge_atTop 2] with s h₁ hs X hX t p
  have product {m : ℝ} (h1 : |(p.1:ℝ)| ≤ m) (h2 : |(p.2:ℝ)| ≤ m) :
      (((1+m)^(1+ε))^2)⁻¹ ≤ weight ε p.1 * weight ε p.2 := by
    have hm : 0 ≤ m := (abs_nonneg _).trans h1
    have key {z : ℤ} (hz : |(z:ℝ)| ≤ m) : ((1+m)^(1+ε))⁻¹ ≤ weight ε z := by
      rw [weight,Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by linarith only [hz]) (by positivity))
    rw [sq,mul_inv]
    exact mul_le_mul (key h1) (key h2) (by positivity) (weight_pos _ _).le
  have hw := mul_pos (weight_pos ε p.1) (weight_pos ε p.2)
  let m := max |p.1| |p.2|
  have hm₁ : |(p.1:ℝ)| ≤ (m:ℤ) := by exact_mod_cast le_max_left |p.1| |p.2|
  have hm₂ : |(p.2:ℝ)| ≤ (m:ℤ) := by exact_mod_cast le_max_right |p.1| |p.2|
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have split : A * (weight ε p.1 * weight ε p.2) = C * ((6*M:ℝ)^(1+ε))^2 * (weight ε p.1 * weight ε p.2) +
      V * ((1+K)^(1+ε))^2 * (weight ε p.1 * weight ε p.2) := by unfold A; ring
  rw [split]
  rcases lt_or_ge m (2*k*M) with h | h
  · have hu : |overlapOf ν X (sideways t s p)| ≤ V := by
      have h2 := hX.grows 2 (by norm_num)
      simp only [sq_abs] at h2
      let Y := X.comp (move (sideways t s p))
      have hs' : (∫ σ, Y σ^2 ∂ν.toMeasure) = ∫ σ, X σ^2 ∂ν.toMeasure := by
        have hp := (Threshold.state_of_free hν).stationary (sideways t s p)
        have h := integral_map hp.aemeasurable (X^2).continuous.aestronglyMeasurable (μ := ν.toMeasure)
        rw [hp.map_eq] at h
        exact h.symm
      have i₁ := integrable_map (X^2) ν
      have i₂ := integrable_map (Y^2) ν
      have h3 : |overlapOf ν X (sideways t s p)| ≤ ∫ σ, (X σ^2 + Y σ^2)/2 ∂ν.toMeasure := by
        refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_map (X*Y) ν).abs ((i₁.add i₂).div_const 2) fun σ => ?_)
        change |X σ * Y σ| ≤ (X σ^2 + Y σ^2)/2
        rw [abs_le]
        constructor <;> nlinarith only [sq_nonneg (X σ - Y σ),sq_nonneg (X σ + Y σ)]
      have h4 : (∫ σ, (X σ^2 + Y σ^2) ∂ν.toMeasure) = (∫ σ, X σ^2 ∂ν.toMeasure) + ∫ σ, Y σ^2 ∂ν.toMeasure :=
        integral_add i₁ i₂
      rw [integral_div,h4,hs'] at h3
      linarith only [h2,h3]
    have hmK : ((m:ℤ):ℝ) ≤ K := by
      change ((m:ℤ):ℝ) ≤ 2*(k:ℝ)*M
      exact_mod_cast h.le
    have h4 := product (hm₁.trans hmK) (hm₂.trans hmK)
    have h5 : 1 ≤ ((1+K)^(1+ε))^2 * (weight ε p.1 * weight ε p.2) := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ((1+K)^(1+ε))^2 by positivity)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have h6 := mul_le_mul_of_nonneg_left h5 hV
    have h7 : 0 ≤ C * ((6*M:ℝ)^(1+ε))^2 * (weight ε p.1 * weight ε p.2) := by positivity
    rw [mul_one] at h6
    linarith only [hu,h6,h7]
  · obtain ⟨j,hj⟩ : ∃ j, |sideways t s p j| = s*m := by
      rcases max_choice |p.1| |p.2| with hh | hh
      · exact ⟨t+1,by rw [sideways_first,abs_mul,Nat.abs_cast]; exact congrArg _ hh.symm⟩
      · exact ⟨t+2,by rw [sideways_second,abs_mul,Nat.abs_cast]; exact congrArg _ hh.symm⟩
    let h' : ℕ := (s*m.toNat)/2
    have hmn : (m.toNat:ℤ) = m := Int.toNat_of_nonneg hm₀
    have hmn' : 2*k*M ≤ m.toNat := by
      zify
      rw [hmn]
      exact h
    have hkm : 1 ≤ k*M := Nat.mul_pos hk hM
    have hm2 : 2 ≤ m.toNat := by
      have : 2*k*M = 2*(k*M) := by ring
      omega
    have a₁ : k*(M*s) ≤ h' := by
      refine (Nat.le_div_iff_mul_le two_pos).mpr ?_
      calc
        _ = s*(2*k*M) := by ring
        _ ≤ _ := Nat.mul_le_mul_left s hmn'
    have a₂ : 2*(h':ℤ) ≤ |sideways t s p j| := by
      rw [hj,← hmn]
      have := Nat.mul_div_le (s*m.toNat) 2
      exact_mod_cast this
    have h₂ := h₁ X hX (sideways t s p) j h' a₁ a₂
    have hsm : 4 ≤ s*m.toNat := (Nat.mul_le_mul hs hm2)
    have a₃ : s*m.toNat ≤ 3*h' := by omega
    have hm' : (0:ℝ) < m.toNat := Nat.cast_pos.mpr (by omega)
    have hh' : (0:ℝ) < h' := Nat.cast_pos.mpr (by omega)
    have a₄ : ((M*s : ℕ):ℝ)/h' ≤ 6*M/(1+m.toNat) := by
      rw [div_le_div_iff₀ hh' (by positivity)]
      have b₁ : ((s*m.toNat : ℕ):ℝ) ≤ ((3*h' : ℕ):ℝ) := by exact_mod_cast a₃
      have b₂ : ((1+m.toNat : ℕ):ℝ) ≤ ((2*m.toNat : ℕ):ℝ) := by exact_mod_cast (show 1+m.toNat ≤ 2*m.toNat by omega)
      push_cast at b₁ b₂ ⊢
      have b₃ := mul_le_mul_of_nonneg_left b₂ (show 0 ≤ (M:ℝ)*s by positivity)
      have b₄ := mul_le_mul_of_nonneg_left b₁ (show 0 ≤ 2*(M:ℝ) by positivity)
      nlinarith only [b₃,b₄]
    have a₅ : ((((M*s : ℕ):ℝ)/h')^(1+ε))^2 ≤ ((6*M:ℝ)^(1+ε))^2 * (((1+(m:ℤ):ℝ)^(1+ε))^2)⁻¹ := by
      have hc : ((m:ℤ):ℝ) = m.toNat := by exact_mod_cast hmn.symm
      rw [hc,← inv_pow,← mul_pow,← div_eq_mul_inv,← Real.div_rpow (by positivity) (by positivity)]
      gcongr
    have a₆ := product hm₁ hm₂
    have a₇ : 0 ≤ V * ((1+K)^(1+ε))^2 * (weight ε p.1 * weight ε p.2) := by positivity
    have a₈ := mul_le_mul_of_nonneg_left (a₅.trans (mul_le_mul_of_nonneg_left a₆ (by positivity))) hC
    linarith only [h₂,a₇,a₈]

theorem lateral_size (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ X : C(Ω,ℝ), Regular ν B (M*s) X → ∀ (t : Fin 3) (n : ℕ),
      size ν (lateral t s n X) ≤ C := by
  obtain ⟨ε,A,hε,hA,h⟩ := covariance_bound hν hB hM
  let S := ∑' z, weight ε z
  have hS : 0 ≤ S := tsum_nonneg fun z => (weight_pos ε z).le
  refine ⟨Real.sqrt (A*S^2),Real.sqrt_nonneg _,?_⟩
  filter_upwards [h] with s hs X hX t n
  refine Real.sqrt_le_sqrt ?_
  let N : ℝ := 2*n+1
  have hN : 0 < N := by positivity
  let Y (p : ℤ × ℤ) := X.comp (move (sideways t s p))
  have pair (p q : ℤ × ℤ) : (∫ σ, Y p σ * Y q σ ∂ν.toMeasure) = overlapOf ν X (sideways t s (q-p)) := by
    have hp := (Threshold.state_of_free hν).stationary (sideways t s p)
    have h := integral_map hp.aemeasurable (X * X.comp (move (sideways t s (q-p)))).continuous.aestronglyMeasurable
      (μ := ν.toMeasure)
    rw [hp.map_eq] at h
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h.symm
    change X (move (sideways t s p) σ) * X (move (sideways t s q) σ) =
      X (move (sideways t s p) σ) * X (move (sideways t s (q-p)) (move (sideways t s p) σ))
    refine congrArg (X (move (sideways t s p) σ) * X ·) (funext fun x => ?_)
    refine congrArg σ ?_
    rw [← sideways_sub]
    abel
  have e : (∫ σ, lateral t s n X σ^2 ∂ν.toMeasure) = N⁻¹^2 * ∑ p ∈ window n, ∑ q ∈ window n, overlapOf ν X (sideways t s (q-p)) := by
    have hp (σ : Ω) : lateral t s n X σ^2 = N⁻¹^2 * ∑ p ∈ window n, ∑ q ∈ window n, Y p σ * Y q σ := by
      have h₀ : lateral t s n X σ = N⁻¹ * ∑ p ∈ window n, Y p σ := by
        simp only [lateral,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,Y,N]
      rw [h₀,mul_pow,sq (∑ p ∈ window n, Y p σ),sum_mul_sum]
    have hi (p q : ℤ × ℤ) : Integrable (fun σ => Y p σ * Y q σ) ν.toMeasure := integrable_map (Y p * Y q) ν
    simp only [hp]
    rw [integral_const_mul,integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
    refine congrArg _ (sum_congr rfl fun p _ => ?_)
    rw [integral_finsetSum _ fun q _ => hi p q]
    exact sum_congr rfl fun q _ => pair p q
  have row (p : ℤ × ℤ) : ∑ q ∈ window n, overlapOf ν X (sideways t s (q-p)) ≤ A*S^2 := by
    refine (sum_le_sum fun q _ => (le_abs_self _).trans (hs X hX t (q-p))).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [window,sum_product]
    simp only [Prod.fst_sub,Prod.snd_sub,← mul_sum]
    rw [← sum_mul,sq]
    exact mul_le_mul (sum_weight hε _ _) (sum_weight hε _ _) (sum_nonneg fun z _ => (weight_pos _ _).le) hS
  have hcard : ((window n).card:ℝ) = N^2 := by
    have hc : (window n).card = (2*n+1)^2 := by
      rw [window,card_product,Int.card_Icc,sq]
      congr 1 <;> omega
    rw [hc]
    push_cast
    rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => row p) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,hcard]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
