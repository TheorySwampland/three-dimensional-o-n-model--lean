module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Report
import Mathlib.Tactic.FieldSimp

/-! Polynomial constants in the overlapping-table estimate. The
weight threshold depends only on the prescribed exponents and
the magnetic profile, not on the finite graph or the pin set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open Window.Prediction (Profile)
open Ramp.White (Tag)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Overlap (singleCost pairCost ordinaryCost pureCost faceCost)

namespace General

variable {C ν M D E P H : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem single_price (C ν E : ℝ) (hm : 1 ≤ M) :
    singleCost C ν (M*E) ≤ singleCost C ν E * M^4 := by
  let x := E * C^2 * C^2 / Profile.tolerance C ν
  have hu : 1 + (M*x)^2 ≤ (1+x^2)*M^2 := by
    rw [mul_pow]
    linarith only [one_le_pow₀ (n := 2) hm]
  have he : M*E*C^2*C^2 / Profile.tolerance C ν = M*x := by
    unfold x
    ring
  unfold singleCost
  rw [he]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 8*(1+(M*x)^2))
      (mul_le_mul_of_nonneg_left hu (by norm_num)) 2)
        (show 0 ≤ (4*C*C)^8 by positivity)) (by positivity : 0 ≤ (8*C)^8)).trans_eq ?_
  unfold x
  ring

theorem pair_price (C ν E : ℝ) (hm : 1 ≤ M) :
    pairCost C ν (M*E) ≤ pairCost C ν E * M^8 := by
  have ho := Overlap.ordinaryCost_nonneg C
  have hp : 0 ≤ 4 * (8*C)^4 := by positivity
  have hm' := one_le_pow₀ (n := 8) hm
  have hs := pow_le_pow_left₀ (Overlap.singleCost_nonneg ..) (single_price C ν E hm) 2
  unfold pairCost
  refine (add_le_add (le_mul_of_one_le_right hp hm')
    (add_le_add (le_mul_of_one_le_right ho hm')
      (mul_le_mul_of_nonneg_left hs (by norm_num)))).trans_eq ?_
  ring

theorem price_factor (C ν D : ℝ) (hm : 1 ≤ M) :
    factor C ν D M ≤ factor C ν D 1 * M^10 := by
  have hp := pair_price C ν (3*D^2) hm
  rw [show M * (3*D^2) = 3*M*D^2 by ring] at hp
  unfold factor
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity)) (sq_nonneg M)) (by norm_num)).trans_eq ?_
  rw [mul_one]
  ring

theorem count_cost (hl : 1/2 ≤ ν) (hu : ν < 3/4) {k : ℕ}
    (hm : 1 ≤ M) (hk : (k:ℝ) ≤ M) :
    Overlap.cost ν k ≤ Overlap.cost ν 1 * M^2 := by
  have hν := Overlap.pureCost_pos (by linarith only [hl] : 0 ≤ 2*ν+3/2)
    (by linarith only [hu] : 2*ν+3/2 < 3)
  have hp := Overlap.pureCost_pos (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num)
  have hd : Overlap.density k ≤ Overlap.density 1 * M := by
    unfold Overlap.density
    rw [Nat.cast_one]
    linarith only [hm,hk]
  have hq := Overlap.density_pos 1
  have hf : faceCost k ≤ faceCost 1 * M := by
    unfold faceCost
    rw [mul_assoc]
    have hh := Overlap.factor_one (by norm_num : (0:ℝ) ≤ 3/2)
      (by norm_num : (3:ℝ)/2 < (↑(2:ℕ) : ℝ))
    exact mul_le_mul_of_nonneg_left hd (by linarith only [hh])
  have hb : 64 * Overlap.density k * pureCost (5/2) ≤
      64 * Overlap.density 1 * pureCost (5/2) * M^2 := by
    refine le_trans (b := 64 * Overlap.density 1 * pureCost (5/2) * M) ?_
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)) (by positivity))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hp.le).trans_eq
      (by ring)
  have ht : 64 * Overlap.density k * faceCost k ≤
      64 * Overlap.density 1 * faceCost 1 * M^2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hf (Overlap.faceCost_pos _).le
      (by positivity)).trans_eq (by ring)
  unfold Overlap.cost
  rw [add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)) hb) hb) ht

def order (p q k : ℕ) := 10*p+2*q+k+1

def decay (p q k n : ℕ) := order p q k * (n+2)

theorem decay_eq {N : ℝ} (hN : 0 < N) (P : ℝ) (p q k n : ℕ) :
    (N^order p q k)^(n+1) * 125^2 * (P / N^decay p q k n) =
      125^2 * P / N^order p q k := by
  rw [decay,pow_mul,pow_succ (N^order p q k) (n+1)]
  have ht := pow_pos hN (order p q k)
  field_simp

theorem price_limit (a : Calibration μ D C ν) (hP : 0 ≤ P) (p q k n : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ l : ℕ, (l:ℝ) ≤ N^q →
      budget C ν D (N^p) l n (N^order p q k) (P / N^decay p q k n) ≤ 1 / N^k := by
  let d := factor C ν D 1
  let b := 125^2 * P + Overlap.cost ν 1
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (d*b)] with N hn hN
  intro l hl
  have hd : 0 ≤ d := factor_nonneg a.profile.one
  have hν := Overlap.cost_pos a.profile.lower a.profile.upper 1
  have hc := Overlap.cost_pos a.profile.lower a.profile.upper l
  have hx := price_factor C ν D (one_le_pow₀ (n := p) hn)
  have hy := count_cost a.profile.lower a.profile.upper (one_le_pow₀ hn) hl
  have hp : 125^2 * P + Overlap.cost ν l ≤ b * (N^q)^2 := by
    unfold b
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_pow₀ hn))) hy
  rw [budget,decay_eq (zero_lt_one.trans_le hn),← add_div]
  refine (mul_le_mul hx (div_le_div_of_nonneg_right hp (by positivity))
    (by positivity) (by positivity)).trans ?_
  change d * (N^p)^10 * _ ≤ _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = ((N^p)^10 * (N^q)^2 * N^k) * (d*b) := by ring
    _ ≤ ((N^p)^10 * (N^q)^2 * N^k) * N := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = N^order p q k := by
      rw [order,pow_succ N (10*p+2*q+k),pow_add N (10*p+2*q) k,pow_add N (10*p) (2*q),
        Nat.mul_comm 10 p,Nat.mul_comm 2 q,pow_mul,pow_mul]

theorem exists_cutoff (a : Calibration μ D C ν) :
    ∃ n : ℕ, 1 ≤ (n:ℝ) * (Overlap.exponent ν - 1) := by
  have hp := sub_pos.mpr (Overlap.exponent_gt a.profile.lower a.profile.upper)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (Overlap.exponent ν - 1))
  exact ⟨n,(div_le_iff₀ hp).mp hn.le⟩

/-- Polynomially many rectangles and polynomial per-site prices
may be fixed before the target decay exponent. The finite-volume
cutoff only needs the magnetic profile exponent. -/
theorem white (a : Calibration μ D C ν) (p q k : ℕ) :
    ∃ m : ℕ, ∀ {P : ℝ}, 0 ≤ P → ∀ᶠ N : ℝ in atTop, ∀ {r : ℕ} {Λ U : Finset Site} {c : Site} {X T : ℝ}
      (σ : SpinConfiguration 2), 0 < X → 2 * (T/X) ≤ N^p / boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
        (L R Y : Ω → Finset Tag) (A : Ω → Finset Site),
      (∀ t, Spec Λ U (L t) (R t) (Y t) T) → 1 ≤ r →
      move c (box (20*r)) ⊆ Λ → U ⊆ move c (box (7*r)) →
      (∀ t, A t ⊆ Λ) → (∀ t, ∃ B : Finset (Site × Site), A t = B.biUnion rect ∧
        (B.card : ℝ) ≤ N^q) →
      Mean μ ρ U U A Λ r (P / N^m) →
      Integrable (fun t => cross (volumeLaw betaChi Λ 0 σ) X (A t) (L t) (R t) (Y t))
        ρ.toMeasure →
      (∫ t, cross (volumeLaw betaChi Λ 0 σ) X
        (A t) (L t) (R t) (Y t) ∂ρ.toMeasure) ≤ 1 / N^k := by
  obtain ⟨n,hn⟩ := exists_cutoff a
  refine ⟨decay p q k n,?_⟩
  intro P hP
  filter_upwards [eventually_ge_atTop (1:ℝ),price_limit a hP p q k n] with N hN h
  intro r Λ U c X T σ hx hp Ω inst ρ L R Y A spec hr hv hu ht hs w hi
  let l := ⌊N^q⌋₊
  have hB (t) : ∃ B : Finset (Site × Site), A t = B.biUnion rect ∧ B.card ≤ l := by
    obtain ⟨B,h₁,h₂⟩ := hs t
    exact ⟨B,h₁,Nat.le_floor h₂⟩
  exact (average a (pow_nonneg (zero_le_one.trans hN) p) σ hx hp L R Y A spec hr hv hu
    (one_le_pow₀ (n := order p q k) hN) hn ht hB (by positivity) w hi).trans
      (h l (Nat.floor_le (by positivity)))

end General

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
