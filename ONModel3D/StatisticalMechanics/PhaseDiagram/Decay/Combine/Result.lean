module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Crossing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Halve
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Paid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Exist
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Planar.Quadratic
import Mathlib.Tactic.Linarith

/-! The infrared scale of the ordinary two-point function vanishes at every boundary
state whose outputs under quadratic growth are `Combine.Output`, summable/vanish.md.
Quadratic growth of the susceptibility is refuted by the real sequence lemma, and
subquadratic growth gives the decay on every axis. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility susceptibility_pos slidingConstant
  slidingConstant_pos)
open Ratio (relative)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The contact bound for the smallest arm mass along the dyadic scales. -/
theorem exists_contact (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hv : Volume i j ν) (ht : Touch i j ν) {a b C : ℝ} (hC : 0 < C)
    (hs : ∀ᶠ n : ℕ in atTop, ∃ w, IsShell i j ν a b C (2 ^ n) w) :
    ∃ D : ℕ → ℝ, Summable D ∧ ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      floor i j ν a b C n ^ 2 ≤ K * Real.sqrt n * D n := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨q, hq⟩ : ∃ q : ℕ, m + 1 ≤ 2 ^ q := ⟨m + 1, Nat.lt_two_pow_self.le⟩
  obtain ⟨K, hK, ht⟩ := ht (2 ^ q) 1 one_pos
  let c := (A / 2 / C) ^ 4
  have hc : 0 < c := by positivity
  let D (n : ℕ) : ℝ := K * (4 * 1024 ^ q * Fourth.deficit i j ν (n + q))
  refine ⟨D, (((summable_nat_add_iff q).mpr hv).mul_left _).mul_left _, 2 / c ^ 2, by positivity, ?_⟩
  have hpow : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [hs, hpow.eventually (ha.eventually (lt_mem_nhds (half_lt_self hA))),
    eventually_ge_atTop 1] with n hs hg hn
  obtain ⟨w, hw⟩ := hs
  have hR : 0 < 2 ^ n := by positivity
  have hR₂ : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  have hf := floor_pos h hij ⟨w, hw⟩
  have h₁ : c * floor i j ν a b C n ≤ Contact.touch ν.toMeasure i j (box (2 ^ q * 2 ^ n))
      (flat (2 ^ q) (2 ^ n)) (box (2 ^ n)) / ((2 ^ n : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (floor_le h hij hw) hc.le).trans
      (arm_le_touch h hij hR (half_pos hA) hC hg.le hm hq hw)
  have h₂ := ht (2 ^ n) hR₂ _ (flat_window Nat.one_le_two_pow _) (box (2 ^ n)) fun x hx => by
    have hx' : x ∈ box (2 ^ q * 2 ^ n) := by
      rw [Pressure.box_mem_iff] at hx ⊢
      have h₃ : ((2 ^ n : ℕ) : ℤ) ≤ ((2 ^ q * 2 ^ n : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left _ (by positivity)
      exact fun k => ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
    rw [flat, ite_eq_left hx']
  rw [deficit_flat h hij] at h₂
  have h₃ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂
  have hD : 0 ≤ D n := by
    have h₄ : 0 < √(1 + Real.log ((2 ^ n : ℕ) : ℝ)) * D n := by
      refine ((by positivity : 0 < (c * floor i j ν a b C n) ^ 2).trans_le h₃).trans_eq ?_
      simp only [D]
      ring
    exact (pos_of_mul_pos_right h₄ (Real.sqrt_nonneg _)).le
  have hlog : √(1 + Real.log ((2 ^ n : ℕ) : ℝ)) ≤ 2 * √n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith [Real.log_two_lt_d9]
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    floor i j ν a b C n ^ 2 * c ^ 2 = (c * floor i j ν a b C n) ^ 2 := by ring
    _ ≤ √(1 + Real.log ((2 ^ n : ℕ) : ℝ)) * D n := h₃.trans_eq (by simp only [D]; ring)
    _ ≤ 2 * √n * D n := mul_le_mul_of_nonneg_right hlog hD
    _ = _ := by ring

/-- Quadratic growth contradicts the outputs. -/
theorem not_quadratic (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) (out : Output i j ν) : False := by
  obtain ⟨a, b, C₀, ha, hab, hB⟩ := out.backward
  obtain ⟨C₁, hC₁, hS⟩ := exists_shell h hij (Frame.newtonian hN h hij hq) ha hab
  let C := max C₀ C₁
  have hC : 0 < C := hC₁.trans_le (le_max_right _ _)
  have hs : ∀ᶠ n : ℕ in atTop, ∃ w, IsShell i j ν a b C (2 ^ n) w :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (hS C (le_max_right _ _))
  obtain ⟨D, sD, contact⟩ := exists_contact h hij (Frame.amplitude hN h hij hq) out.volume
    out.touch hC hs
  obtain ⟨μ, hμ, sμ, halving⟩ := halving_of_interval
    (fun n => (Ratio.relative_pos h hij n).le) out.steady out.drop out.interval
  obtain ⟨δ, hδ, M, n₀, K, hK, cross⟩ := hB C (le_max_left _ _)
  refine false_of_eventually (Ratio.relative_pos h hij)
    (hs.mono fun n hn => floor_pos h hij hn) out.steady (fun η hη => ?_) hμ sμ halving
    ⟨δ, hδ, M, n₀, K, hK, cross⟩ sD contact
  exact eventually_atTop.mp (out.late η hη)

/-- The susceptibility is subquadratic. -/
theorem subquadratic (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (out : Quadratic ν → Output i j ν) :
    Tendsto (fun n : ℕ => susceptibility ν n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  by_contra hn
  have hq : Quadratic ν := Stiffness.quadratic_of_not_tendsto slidingConstant_pos
    (fun n => (susceptibility_pos (fun x => (h.point x).1) n).le) h.scale hn
  exact not_quadratic hN h hij hq (out hq)

/-- On every axis the two-point function is `o(1/R)`. -/
theorem axial_decay (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (out : Quadratic ν → Output i j ν) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R : ℝ) * spinTwoPoint ν (Pi.single k (R : ℤ))) atTop (𝓝 0) := by
  obtain ⟨hr, hs, hp⟩ := Growth.reflected h
  exact Stiffness.axial_decay_of_subquadratic hr hs hp.twoPoint_nonneg
    (subquadratic hN h hij out) k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
