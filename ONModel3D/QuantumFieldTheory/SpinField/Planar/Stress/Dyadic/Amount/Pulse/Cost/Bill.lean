module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Fee

/-! Summing the innovations over all requested masks and both spin components. -/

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

attribute [local instance] hasSpin

/-- Expected squared innovation summed over all rows. The two copies at
a site may have different weights, and each row uses its own mask. -/
def bill (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site)
    (x : K → Site) (b : K → ℝ) (m : K → K → Bool) :=
  ∑ k, b k ^ 2 * ∑ i : Fin 2, ∫ z,
    change ⟨condDistrib id (read S) μ.toMeasure z, inferInstance⟩
      (fun u σ => b u.1 * coord u.2 (x u.1) σ) (coord i (x k)) (m k)
      ∂μ.toMeasure.map (read S)

theorem bill_le (hc : Covers hβ Λ S V B M X f) (hf : ∀ a d, 0 ≤ f a d)
    (hm : 0 ≤ M) (hX : 0 < X) (hB : 1 ≤ B) (hx : ∀ k, (x k).val ∈ V)
    (hn : Twice (sites x)) (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, b k ^ 2 ≤ M / X)
    (m : K → K → Bool)
    (hh : ∀ k l, (x k).val ∉ S → m k l = true → ((x k).val, (x l).val) ∈ H) :
    bill (volumeLaw β Λ 0 σ₀) S (sites x) b m ≤
      16 * M ^ 2 / (B:ℝ)^6 * ∑ a ∈ V, ∑ d ∈ V, masked H f a d := by
  let W := masked H f
  have hw : ∀ a d, 0 ≤ W a d := masked_nonneg hf H
  have hd : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  let F (k : K) := ∑ l, W (sites x k) (sites x l)
  have hp (k : K) : 0 ≤ F k := sum_nonneg fun _ _ => hw _ _
  let A := 2 * (M / X) * (X / (B:ℝ)^3)^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hl (k : K) (i : Fin 2) :
      (∫ z, change (prior (β := β) Λ S σ₀ z) (wires x b)
        (coord i (x k).val) (m k) ∂(P).map (read S)) ≤ A * F k := by
    rw [innovation hβ Λ S σ₀ x b (m k) i (x k)]
    exact integral_fee_le hβ Λ S hc hf hm hX hx hn hb hq (m k) _ (hx k) (hh k) i
  have hs : bill (volumeLaw β Λ 0 σ₀) S (sites x) b m ≤ (M / X * 2 * A) * ∑ k, F k := by
    rw [bill, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have h := sum_le_sum (s := univ) fun i _ => hl k i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (hq k) (by have := hp k; positivity)).trans_eq (by ring))
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (sum_pairs (x := sites x) hx hn hw) (by positivity : 0 ≤ M / X * 2 * A)).trans_eq ?_)
  unfold W A
  field_simp
  ring

theorem sparse_bill {γ C ε : ℝ} (hg : 1 < γ) (hm : 0 < M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Λ S : Finset Site} (σ₀ : SpinConfiguration 2)
      {V : Finset Site} {B : ℕ} {X : ℝ} {f : Site → Site → ℝ},
      Covers hβ Λ S V B M X f → (∀ a d, 0 ≤ f a d) →
      (∑ a ∈ V, ∑ d ∈ V, f a d ^ γ) ≤ C * (B:ℝ)^6 →
      0 < X → 1 ≤ B → ∀ {K : Type} [Fintype K] (x : K → ↥Λ)
        (b : K → ℝ) (m : K → K → Bool) (H : Finset (Site × Site)),
      (∀ k, (x k).val ∈ V) → Twice (sites x) → (∀ k, 0 ≤ b k) →
      (∀ k, b k ^ 2 ≤ M / X) → (H.card : ℝ) ≤ δ * (B:ℝ)^6 →
      (∀ k l, (x k).val ∉ S → m k l = true → ((x k).val, (x l).val) ∈ H) →
      bill (volumeLaw β Λ 0 σ₀) S (sites x) b m ≤ ε := by
  obtain ⟨δ,hd,hu⟩ := sparse (I := Site) (C := C) hg
    (show 0 < ε / (16 * M^2) by positivity)
  refine ⟨δ,hd,?_⟩
  intro Λ S σ₀ V B X f hc hf hs hX hB K _ x b m H hx hn hb hq hh hh'
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  refine (bill_le hβ Λ S σ₀ hc hf hm.le hX hB hx hn hb hq m hh').trans ?_
  refine (mul_le_mul_of_nonneg_left (hu (by positivity) hf hs hh) (by positivity :
    0 ≤ 16 * M ^ 2 / (B:ℝ)^6)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
