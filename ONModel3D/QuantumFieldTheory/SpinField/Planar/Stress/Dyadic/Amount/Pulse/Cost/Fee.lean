module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Innovation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Price

/-! A row-wise innovation estimate uniform in the choice of the other rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open scoped ProbabilityTheory

variable {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site) (σ₀ : SpinConfiguration 2)

local notation "G" => freeGraph hβ Λ
local notation "D" => observedSites Λ S
local notation "P" => ProbabilityMeasure.toMeasure (volumeLaw β Λ 0 σ₀)

open Finset

variable {K : Type} [Fintype K] {x : K → ↥Λ} {b : K → ℝ} {V : Finset Site}
    {f : Site → Site → ℝ} {M X : ℝ} {B : ℕ} {H : Finset (Site × Site)}

def masked (H : Finset (Site × Site)) (f : Site → Site → ℝ) (a d : Site) :=
  if (a,d) ∈ H then f a d else 0

theorem masked_nonneg (hf : ∀ a d, 0 ≤ f a d) (H : Finset (Site × Site)) (a d : Site) :
    0 ≤ masked H f a d :=
  ite_nonneg (hf _ _) le_rfl

/-- A common deterministic majorant must work for every partial reading. -/
def Covers (V : Finset Site) (B : ℕ) (M X : ℝ) (f : Site → Site → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (A : Channel ↥Λ J), (∀ u, 0 ≤ A.amp u) →
    (∀ a, A.price a ≤ 4 * M / X) → ∀ (a d : ↥Λ), a.val ∈ V → d.val ∈ V →
      ∀ i j, A.moment G D i j a d 2 ≤ f a.val d.val * (X / (B:ℝ)^3)^2

theorem fee_nonneg (x : K → ↥Λ) (b : K → ℝ) (m : K → Bool) (i : Fin 2)
    (a : ↥Λ) (t : ℝ) : 0 ≤ fee G D x b m i a t := by
  refine sum_nonneg fun k _ => ?_
  split
  · exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  exact le_rfl

theorem fee_le (hc : Covers hβ Λ S V B M X f) (hf : ∀ a d, 0 ≤ f a d)
    (hm : 0 ≤ M) (hX : 0 < X) (hx : ∀ k, (x k).val ∈ V) (hn : Twice (sites x))
    (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, b k ^ 2 ≤ M / X)
    (m : K → Bool) (a : ↥Λ) (ha : a.val ∈ V)
    (hh : ∀ l, a.val ∉ S → m l = true → (a.val, (x l).val) ∈ H)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    fee G D x b m i a t ≤
      2 * (M / X) * (X / (B:ℝ)^3)^2 * ∑ l, masked H f a.val (x l).val := by
  let A := panel x b m t
  have hp := hc A (panel_positive x hb m t)
    (price_le (twice_subtype hn) hm hX hq m ht)
  rw [fee, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hl : 0 ≤ masked H f a.val (x l).val := masked_nonneg hf _ _ _
  by_cases h : m l = true
  · rw [ite_eq_left h]
    have hz (j) : A.moment G D i j a (x l) 2 ≤
        masked H f a.val (x l).val * (X / (B:ℝ)^3)^2 := by
      by_cases hs : a.val ∈ S
      · have hs' : a ∈ D ∨ x l ∈ D := .inl ((mem_observedSites ..).mpr hs)
        simp only [Channel.moment, A.cov_zero _ _ _ _ i j hs', abs_zero,
          zero_pow (by decide : 2 ≠ 0), integral_zero]
        positivity
      rw [masked, ite_eq_left (hh l hs h)]
      exact hp a (x l) ha (hx l) i j
    have he := sum_le_sum (s := univ) fun j _ => hz j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (hq l) (by positivity)).trans_eq (by ring))
  rw [ite_eq_right h]
  positivity

theorem integral_fee_le (hc : Covers hβ Λ S V B M X f) (hf : ∀ a d, 0 ≤ f a d)
    (hm : 0 ≤ M) (hX : 0 < X) (hx : ∀ k, (x k).val ∈ V) (hn : Twice (sites x))
    (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, b k ^ 2 ≤ M / X)
    (m : K → Bool) (a : ↥Λ) (ha : a.val ∈ V)
    (hh : ∀ l, a.val ∉ S → m l = true → (a.val, (x l).val) ∈ H)
    (i : Fin 2) :
    (∫ t in (0:ℝ)..1, fee G D x b m i a t) ≤
      2 * (M / X) * (X / (B:ℝ)^3)^2 * ∑ l, masked H f a.val (x l).val := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (integral_mono_of_nonneg (.of_forall (fee_nonneg hβ Λ S x b m i a))
    (integrable_const (2 * (M / X) * (X / (B:ℝ)^3)^2 *
      ∑ l, masked H f a.val (x l).val)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fee_le hβ Λ S hc hf hm hX hx hn hb hq m a ha hh i (Set.Ioc_subset_Icc_self ht)
  simp [Real.volume_Ioc, Measure.real]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
