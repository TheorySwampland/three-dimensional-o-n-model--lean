module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Failure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Failure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The local counts hold before every level except on a set of first
exits of small probability, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Filter Finset MeasureTheory Scale StatisticalMechanics

private theorem power_small (c : ℝ) {a b : ℝ} (h : b < a) :
    ∀ᶠ N : ℝ in atTop, c * N^(-a) ≤ N^(-b) := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop c,
    eventually_gt_atTop (0:ℝ)] with N hc hn
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn.le _)).trans_eq ?_
  rw [← Real.rpow_add hn]
  congr 1
  ring

private theorem power_term {N s c : ℝ} {m : ℕ} (hn : 1 ≤ N) (hc : 0 ≤ c) (hs : 4 ≤ s*m) :
    N^3 * (c/N^s)^m ≤ c^m * N^(-(1:ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have h : N^3 * (N^s)⁻¹^m ≤ N^(-(1:ℝ)) := by
    rw [← Real.rpow_neg hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast N 3,
      ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith only [hs])
  rw [div_eq_mul_inv,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hc m)

private theorem failure {ν : State} {R m : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {c : Site}
    (hU : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hs : step t.J ≤ tolerance t.α)
    (hm : 4 ≤ tolerance t.α / 4 * m) (h₂ : 2 ≤ N^(tolerance t.α / 4))
    (hm₁ : 2 * (m:ℝ) ≤ N^(tolerance t.α / 4)) (hm₂ : 16 * (m:ℝ) ≤ N^(11 * tolerance t.α / 50))
    (ω : t.Ω U) :
    (∑ i ∈ range t.f, (t.exits U).real (t.good ω i)ᶜ) ≤
      t.J * (t.volume^2 * 250^m) * N^(-(1:ℝ)) + t.J * (t.volume^4 * 31250^m) * N^(-(1:ℝ)) +
        t.J * (t.volume^2 * 42875) * N^(-(margin t.α / 2)) := by
  have hn₁ := t.size.one
  have hp := t.size.base
  have hτ := t.tolerance_pos
  have hv := t.volume_pos.le
  have hB := t.block_cube hU hn
  have hdeg : 8 * (m:ℝ) * t.degree ≤ N^(tolerance t.α / 2) := by
    have h₃ : (t.degree : ℝ) ≤ 2 * N^(tolerance t.α / 4 + 3 * t.fineness) :=
      Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hp.le _))
    calc
      _ ≤ 8 * (m:ℝ) * (2 * N^(tolerance t.α / 4 + 3 * t.fineness)) :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = 16 * (m:ℝ) * N^(tolerance t.α / 4 + 3 * t.fineness) := by ring
      _ ≤ N^(11 * tolerance t.α / 50) * N^(tolerance t.α / 4 + 3 * t.fineness) :=
        mul_le_mul_of_nonneg_right hm₂ (Real.rpow_nonneg hp.le _)
      _ = _ := by
        rw [← Real.rpow_add hp]
        congr 1
        unfold fineness
        ring
  let P₁ (z : t.Stops U) := ∀ u ≤ t.f, ∀ x ∈ t.tests t.fineness, ∀ b : ↥(t.B U),
    ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α / 4) * (1 + t.crowd u x)
  let P₂ (z : t.Stops U) := ∀ u ≤ t.f, ∀ v ≤ t.f, ∀ j ≤ t.f, ∀ x ∈ t.tests t.fineness,
    x ≤ t.height j → ∀ b : ↥(t.B U), (∀ c, (t.nearby ω z u c x).card ≤ t.degree ∧
      (t.nearby ω z v c x).card ≤ t.degree) →
      ((t.pairs ω z u v b (t.height j) x).card : ℝ) ≤
        N^(tolerance t.α / 2) * (1 + t.crowd u (t.height j) * t.crowd v x)
  let P₃ (z : t.Stops U) := ∀ u ≤ t.f, ∀ v ≤ t.f,
    |t.height u - t.height v| ≤ separation t.α → ¬ t.Close ω z u v
  let p := t.volume^2 * 250^m * N^(-(1:ℝ)) + t.volume^4 * 31250^m * N^(-(1:ℝ)) +
    t.volume^2 * 42875 * N^(-(margin t.α / 2))
  have hp₀ : 0 ≤ p := by
    have h₃ := Real.rpow_nonneg hp.le (-(1:ℝ))
    have h₄ := Real.rpow_nonneg hp.le (-(margin t.α / 2))
    positivity
  have hone (i) (hi : i ∈ range t.f) : (t.exits U).real (t.good ω i)ᶜ ≤ p := by
    have hsub : (t.good ω i)ᶜ ⊆ ({z | ¬ P₁ z} ∪ {z | ¬ P₂ z}) ∪ {z | ¬ P₃ z} := by
      intro z hz
      by_contra hn
      simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hn
      exact hz (Tested.sparse t ⟨hn.1.1,hn.2,hn.1.2⟩ h₂ (mem_range.mp hi))
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
    · refine (t.single_failure ω hB hm₁).trans ?_
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (power_term hn₁ (by norm_num) hm) (by positivity)
    · refine (t.pair_failure ω hB hdeg).trans ?_
      rw [mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left (power_term hn₁ (by norm_num) ?_) (by positivity)
      have := mul_nonneg hτ.le (Nat.cast_nonneg (α := ℝ) m)
      linarith only [hm,this]
    · exact (t.close_failure ω hU hs).trans_eq (by ring)
  refine (sum_le_card_nsmul _ _ _ hone).trans ?_
  rw [card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.stop.index) hp₀).trans_eq ?_
  ring

/-- Before every level the surviving centers are sparse, except with a
small probability of the first exits. -/
theorem sparse_probability {α : ℝ} {J : ℕ} (ha : 0 < α) (ha' : α ≤ 1/8)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) :
    ∀ᶠ N : ℝ in atTop, ∀ {β : ℝ} {ν : State} {R : ℕ} {U : Finset Site} {c : Site}
      (t : Grid β ν R N), t.α = α → t.J = J → U ⊆ move c (box (2*R)) →
      ∀ ω : t.Ω U, (∑ i ∈ range t.f, (t.exits U).real (t.good ω i)ᶜ) ≤ N^(-tolerance α) := by
  have hτ : 0 < tolerance α := hh.trans_le hf
  have hmargin : margin α / 2 = 4096 * tolerance α := by
    unfold tolerance separation
    ring
  have hone : tolerance α < 1/2 := by
    have := mul_le_mul ha' ha' ha.le (by norm_num : (0:ℝ) ≤ 1/8)
    unfold tolerance separation margin
    linarith only [this]
  let m := ⌈16/tolerance α⌉₊
  have hm : 4 ≤ tolerance α / 4 * m := by
    have h := Nat.le_ceil (16/tolerance α)
    rw [div_le_iff₀ hτ] at h
    linarith only [h]
  let V : ℝ := ((⌈1/(tolerance α / 100)⌉₊ + J + 2 : ℕ) : ℝ)
  have hbig {s : ℝ} (hs : 0 < s) (c : ℝ) : ∀ᶠ N : ℝ in atTop, c ≤ N^s :=
    (tendsto_rpow_atTop hs).eventually_ge_atTop c
  filter_upwards [eventually_ge_atTop (343:ℝ),hbig (by positivity : 0 < tolerance α / 4) 2,
    hbig (by positivity : 0 < tolerance α / 4) (2*m),
    hbig (by positivity : 0 < 11 * tolerance α / 50) (16*m),
    power_small (3 * (J * (V^2 * 250^m))) (by linarith only [hone] : tolerance α < 1),
    power_small (3 * (J * (V^4 * 31250^m))) (by linarith only [hone] : tolerance α < 1),
    power_small (3 * (J * (V^2 * 42875)))
      (by rw [hmargin]; linarith only [hτ] : tolerance α < margin α / 2)]
    with N hn h₂ h₃ h₄ h₅ h₆ h₇ β ν R U c t hα hJ hU ω
  have hV : t.volume = V := by
    unfold volume fineness
    rw [hα,hJ]
  have h := failure t hU hn (by rw [hα,hJ]; exact hf) (m := m) (by rw [hα]; exact hm)
    (by rw [hα]; exact h₂) (by rw [hα]; exact h₃) (by rw [hα]; exact h₄) ω
  rw [hV,hα,hJ] at h
  linarith only [h,h₅,h₆,h₇]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
