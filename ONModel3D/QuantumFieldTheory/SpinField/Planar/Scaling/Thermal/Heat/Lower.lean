module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Neutral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Polynomial lower bound for a neutral local denominator, as in
`heated/budget.md` (4). Pair the charges in an arbitrary fixed order.
At each step the reversed word pays the crude Wick upper bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (radius)
open Reheat (kernel profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
  {η Δ C R t : ℝ} {ℓ : ℕ → ℕ} {P Q : FieldLaw 2}

private theorem multiply {c d k K L A F X Y Z : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hk : 0 < k) (ha : 0 < A)
    (hf : k ≤ F) (hx : c * d ^ K ≤ X) (hy : 0 ≤ Y)
    (hz : d ^ L * Z ≤ A) (he : F^2 * X^2 ≤ Y * Z) :
    (k^2 * c^2 / A) * d ^ (2*K+L) ≤ Y := by
  have hl := mul_le_mul (pow_le_pow_left₀ hk.le hf 2)
    (pow_le_pow_left₀ (by positivity : 0 ≤ c * d ^ K) hx 2) (sq_nonneg _) (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  calc
    _ = d ^ L * (k ^ 2 * (c * d ^ K) ^ 2) := by
      rw [Real.rpow_add hd, two_mul, Real.rpow_add hd]
      ring
    _ ≤ d ^ L * (Y * Z) := mul_le_mul_of_nonneg_left (hl.trans he) (Real.rpow_nonneg hd.le L)
    _ = Y * (d ^ L * Z) := by ring
    _ ≤ Y * A := mul_le_mul_of_nonneg_left hz hy

/-- One lower constant for all two-leg words of diameter at most
the prescribed positive radius. -/
theorem pair_lower (hg : Relative (profile P))
    (hrad : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x))
    (hR : 0 < R) :
    ∃ k > (0 : ℝ), ∀ x : Point 2, x ≠ 0 → radius x ≤ R → k ≤ kernel P x := by
  obtain ⟨A,hA,h⟩ := hg.ratio
  have hp := zero_lt_one.trans_le hA
  obtain ⟨k,hk,he⟩ : ∃ k > (0 : ℝ), k * A = profile P R :=
    ⟨_, div_pos (hg.positive _ hR) hp, div_mul_cancel₀ _ hp.ne'⟩
  refine ⟨k,hk,fun x hx hr => ?_⟩
  rw [hrad _ hx]
  apply le_of_mul_le_mul_right _ hp
  rw [he,mul_comm]
  exact (h _ _ (radius_pos hx) hr).1

/-- A local table of `n` positive and `n` negative legs, enumerated in
pairs. The powers may depend on `n`, but not on the actual positions.
The same proof works at every allowed diameter, independently of where
the table is centered. -/
theorem lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hR : 0 < R) (n : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ y : Config 2 (2*n), ∀ d ∈ Set.Ioc (0:ℝ) 1,
      (∀ i j, i ≠ j → d ≤ dist (y i) (y j)) →
      (∀ i j, radius (y i - y j) ≤ R) →
      c * d ^ K ≤ cosine P (neutral n) y := by
  have hr := Reheat.kernel_radial hν hS hp h hT ht hz
  obtain ⟨k,hk,hl⟩ := pair_lower hg.relative hr hR
  obtain ⟨Δ,hΔ,_,he⟩ := exponent hg.gap
  obtain ⟨C,hC,hcost⟩ := pairCost_of_strict hg hr hΔ he
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  induction n with
  | zero =>
    refine ⟨1,0,zero_lt_one,le_rfl,fun y d _ _ _ => ?_⟩
    rw [Real.rpow_zero, one_mul, vacuum hν hS hp h hT ht]
  | succ n ih =>
    obtain ⟨c,K,hc,hK,ih⟩ := ih
    let N := 2*n+2
    let A := (2:ℝ)^N * Component.wickCost N C
    have hA : 0 < A := mul_pos (by positivity) (Component.wickCost_pos N C)
    refine ⟨k^2 * c^2 / A, 2*K + Δ*N, by positivity, by positivity, fun y d hd hy hdiam => ?_⟩
    have hi : Function.Injective (show Config 2 (2*n+2) from y) := by
      intro i j hij
      by_contra hn
      exact (hd.1.trans_le (hy i j hn)).ne (dist_eq_zero.mpr hij).symm
    have hv := ih (tail y) d hd
      (fun i j hij => hy _ _ (fun e => hij (Fin.succ_injective _ (Fin.succ_injective _ e))))
      (fun i j => hdiam i.succ.succ j.succ.succ)
    have hpos := nonneg hν hS hp h hT ht (append true (neutral n)) hi
    have hu := upper hν hS hp h hT ht hC.le hcost (append false (neutral n)) y hd hy
    have hm := opposite hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated (neutral n) hi
    exact multiply hc hd.1 hk hA (hl _ (sub_ne_zero.mpr (head_ne hi)) (hdiam 0 1))
      hv hpos hu hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
