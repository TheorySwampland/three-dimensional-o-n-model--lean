module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! All finite precisions are handled by the same local bound, at a smaller integer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open Finset

/-- Shrink an integer radius until the precision fits the local scale.
The extra one is the contribution of the zero-radius case. -/
theorem choose_radius (R : ℕ) {E L : ℝ} (hL : 0 < L) :
    ∃ r : ℕ, r ≤ R ∧
      (r = 0 ∨ E^2 * ((r:ℝ)+1)^3 ≤ L^2 * ((R:ℝ)+1)^3) ∧
      (((R:ℝ)+1)/(r+1))^12 ≤ (8 * (1 + (E/L)^2))^4 := by
  classical
  let P (t : ℕ) := t = 0 ∨ E^2 * ((t:ℝ)+1)^3 ≤ L^2 * ((R:ℝ)+1)^3
  let U := (range (R+1)).filter P
  have hU : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos R),Or.inl rfl⟩⟩
  let r := U.max' hU
  have hr : r ∈ U := U.max'_mem hU
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
  have hrR : r ≤ R := Nat.le_of_lt_succ (mem_range.mp h₁)
  refine ⟨r,hrR,h₂,?_⟩
  suffices h : (((R:ℝ)+1)/(r+1))^3 ≤ 8 * (1 + (E/L)^2) by
    simpa only [← pow_mul,show 3*4 = (12:ℕ) by rfl] using pow_le_pow_left₀ (by positivity) h 4
  rcases hrR.eq_or_lt with hl|hl
  · rw [hl,div_self (by positivity),one_pow]
    linarith only [sq_nonneg (E/L)]
  have hn : ¬ P (r+1) := fun hp =>
    (Nat.lt_succ_self r).not_ge (le_max' U (r+1)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ hl),hp⟩))
  have hf := lt_of_not_ge (not_or.mp hn).2
  push_cast at hf
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (show (r:ℝ)+1+1 ≤ 2*(r+1:ℝ) by linarith only [Nat.cast_nonneg (α := ℝ) r]) 3)
    (sq_nonneg E)
  rw [div_pow,div_pow,div_le_iff₀ (by positivity)]
  have hg : 0 < L^2 := sq_pos_of_pos hL
  field_simp
  linarith only [hf,hh,mul_nonneg hg.le (show 0 ≤ ((r:ℝ)+1)^3 by positivity)]

variable {G : ℕ → ℝ} {C ν E : ℝ} {R r : ℕ}

namespace Profile

theorem quartic (h : Profile G C ν) (hr : r ≤ R) :
    (((r:ℝ)+1)^3 * G r^2)^2 * ((R:ℝ)+1)^3 ≤
      C^4 * ((r:ℝ)+1)^3 * (((R:ℝ)+1)^3 * G R^2)^2 := by
  have hg := h.compare hr (m := 4) (n := 3) (by push_cast; linarith only [h.upper])
  rw [mul_pow,← pow_mul, ← pow_mul,show 2*2 = (4:ℕ) by decide]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)).trans_eq ?_
  field_simp

theorem room (h : Profile G C ν) (hr : r ≤ R)
    (hc : (E*C^2)^2 * ((r:ℝ)+1)^3 ≤ (tolerance C ν)^2 * ((R:ℝ)+1)^3) :
    E / (((R:ℝ)+1)^3 * G R^2) ≤ precision G C ν r := by
  have hs := h.pos r
  have ht := h.pos R
  have he := h.tolerance_pos
  rw [precision,div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow _ (((R:ℝ)+1)^3 * G R^2)]
  apply le_of_mul_le_mul_right _ (show 0 < ((R:ℝ)+1)^3 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (h.quartic hr) (sq_nonneg E)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg (((R:ℝ)+1)^3 * G R^2))
  linarith only [h₁,h₂]

end Profile

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)
open Thermal.Dose (arm)

variable {Λ : Finset Site} {β : ℝ} {x : ↥Λ}
    {ι : Type} [Fintype ι]

/-- The precision need not be small. One common shrinkage of the cube
costs at most the eighth power of the total normalized precision. -/
theorem at_precision (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      E / (((R:ℝ)+1)^3 * G R^2)) (i : Fin 2) :
    moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤
        (4*C*C)^16 * (8*(1+(E*C^2 / Profile.tolerance C ν)^2))^4 * G R^16 := by
  obtain ⟨s,hsR,hp,hcost⟩ := choose_radius R (E := E*C^2) h.tolerance_pos
  have hb : moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤ (4*C*G s)^16 := by
    rcases hp with h0|hp
    · rw [h0]
      refine ((frame A D ξ).test x i |>.moment_le _ (A.input_cont D ξ).measurable 16).trans ?_
      exact pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h.one) h.initial) 16
    have hn' : move x.val (box (s+1)) ⊆ Λ :=
      (move_inside (by rw [gap_self]; omega : gap x.val x.val + (s+1) ≤ R+1)).trans hn
    have ht : move x.val (box s) ⊆ move x.val (box R) :=
      move_inside (by rw [gap_self]; omega)
    exact single hβ h ha A D ξ hn' (fun y hy hy' => hD y hy (ht hy')) hA
      (fun j => (hs j).trans (h.room hsR hp)) i
  apply hb.trans
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h.sixteen hsR) (by positivity)).trans ?_
  rw [mul_pow (4*C) C]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity))
      (by positivity : 0 ≤ G R ^ 16)) (by positivity : 0 ≤ (4*C)^16)).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
