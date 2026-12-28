module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Test

/-! The least eventual price, with a floor of one. A strict
violation yields a genuine field test in arbitrarily large periodic
volumes. No compactness of the set of field clocks is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Bridge (response response_nonneg)
open Weak (ghost reach level level_sq)

variable {l s t : ℕ} {K : ℝ}

def allowed (l t : ℕ) : Set ℝ :=
  {K | 1 ≤ K ∧ ∀ᶠ P : Side in atTop, Uniform P K l t}

def price (l t : ℕ) := sInf (allowed l t)

theorem allowed_bdd (l t : ℕ) : BddBelow (allowed l t) := ⟨1,fun _ h => h.1⟩

theorem allowed_nonempty (hl : 1 ≤ l) (t : ℕ) : (allowed l t).Nonempty := by
  let C := ((box (3*t)).card:ℝ) * level betaChi t^2
  exact ⟨max 1 C,le_max_left ..,Eventually.of_forall fun P =>
    (finite P hl t).mono (le_max_right ..)⟩

theorem price_ge (hl : 1 ≤ l) (t : ℕ) : 1 ≤ price l t :=
  le_csInf (allowed_nonempty hl t) (fun _ h => h.1)

theorem price_le (h : ∀ᶠ P : Side in atTop, Uniform P K l t) :
    price l t ≤ max 1 K :=
  csInf_le (allowed_bdd _ _) ⟨le_max_left ..,h.mono fun _ hu => hu.mono (le_max_right ..)⟩

theorem above_price (hl : 1 ≤ l) (h : price l t < K) :
    ∀ᶠ P : Side in atTop, Uniform P K l t := by
  obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt (allowed_nonempty hl t) h
  exact hc.2.mono fun _ hu => hu.mono hc'.le

theorem twice (hl : 1 ≤ l) (t : ℕ) :
    ∀ᶠ P : Side in atTop, Uniform P (2 * price l t) l t :=
  above_price hl (by linarith only [price_ge hl t])

theorem price_upper (hl : 1 ≤ l) (ht : 1 ≤ t) :
    price l t ≤ max 1 (343 * X betaChi t) := by
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine (price_le (Eventually.of_forall fun P => finite P hl t)).trans
    (max_le_max le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right (Jump.tile_size ht).2 (sq_nonneg _)).trans_eq
    (by rw [level_sq hb]; field_simp)

theorem price_controls {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hl : 4 ≤ l)
    (h : ∀ t : ℕ, 1 ≤ t → price l t ≤ K) : RowEstimate ν := by
  have hl' : 1 ≤ l := by omega
  have hk := (price_ge hl' 1).trans (h 1 le_rfl)
  have hu (t) (ht : 1 ≤ t) : ∀ᶠ P : Side in atTop, Uniform P (K+1) l t :=
    above_price hl' ((h t ht).trans_lt (lt_add_one _))
  exact ((tests hν hl (by linarith : 0 < K+1) hu).root hν).estimate hν

def Witness (P : Side) (l t : ℕ) (K : ℝ) : Prop :=
  ∃ o : Cube P, ∃ S : Finset (Cube P), Disjoint S (ball (l*t) o) ∧
  ∃ q, Fresh (ball (l*t) o) q ∧ ∃ y ∉ ball (l*t) o,
    0 < Jump.mean (graph P) q (place o) (box (3*t)) y ∧
    ∃ h : ℝ, ∃ hh : 0 ≤ h, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
    ∃ f : ℝ, 0 < f ∧ f ≤ level betaChi t * Real.sqrt u ∧
      let Q := Source.table q u
      let W := ghost (graph P) S hh
      (∀ i ∈ ball (3*t) o, response W Q (some i) none ≤ f) ∧
      K * Jump.mean (graph P) q (place o) (box (3*t)) y * f <
        (reach W Q (some y) none (Source.physical fun i => i ∈ ball t o)).toReal *
          level betaChi t ^ 2

theorem witness (hl : 1 ≤ l) (hK : 1 ≤ K) (h : K < price l t) :
    ∃ᶠ P : Side in atTop, Witness P l t K := by
  by_contra hn
  have h₀ : ∀ᶠ P : Side in atTop, ¬ Witness P l t K := not_frequently.mp hn
  apply h.not_ge
  rw [← max_eq_right hK]
  refine price_le ?_
  filter_upwards [h₀] with P hp
  intro o S hS q hq y hy a ha u hu hu' f hf he hcap
  by_contra! hv
  refine hp ⟨o,S,hS,q,hq,y,hy,?_,a,ha,u,hu,hu',f,hf,he,hcap,hv⟩
  have hm : 0 ≤ Jump.mean (graph P) q (place o) (box (3*t)) y :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _)
  have ht := finite P hl t o S hS q hq y hy a ha u hu hu' f hf he hcap
  exact lt_of_le_of_ne hm (fun h' => by rw [← h',mul_zero,zero_mul] at ht hv; exact hv.not_ge ht)

theorem half_witness (hl : 1 ≤ l) (h : 1 < price l t) :
    ∃ᶠ P : Side in atTop, Witness P l t ((price l t+1)/2) :=
  witness hl (by linarith only [h]) (by linarith only [h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
end
