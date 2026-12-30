module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Ladder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of every fixed moment along a ladder. The mean decays, and a
very high moment grows more slowly than any prescribed rate. A split at
a moving height combines the two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open Recovery.Layer.Band.Tree (extent width_extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {H : ℝ}

/-- The growth over `j+1` levels, with the power of one level spread over
all of them. -/
theorem Ladder.growth (hH : 0 < H) (hp : Pin H) (w : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ m j : ℕ, ∃ D > (0:ℝ), ∀ {t r β : ℕ → ℕ} {g e : ℕ → Ω → ℝ},
      Ladder m q t r β g e → ∀ l : ℕ, size (w+1) (r (l+j+1)) (g (l+j+1)) ≤
        C*(((width m:ℝ)^(3*(j+1)))^((w+1:ℕ):ℝ)⁻¹*size (w+1) (r l) (g l)+
          (width m:ℝ)^(3*(j+1))*size 1 (r l) (g l))+
            D*∑ i ∈ range (j+1), size (w+1) (r (l+i+1)) (e (l+i+1)) := by
  obtain ⟨C,hC,hgather⟩ := size_gather hH hp w q hq
  refine ⟨C,hC,fun m j => ?_⟩
  have hcard (i : ℕ) : ((box (extent m i)).card:ℝ) = (width m:ℝ)^(3*(i+1)) := by
    rw [box_card,Nat.cast_pow]
    change ((width (extent m i):ℕ):ℝ)^3 = _
    rw [width_extent,Nat.cast_pow,← pow_mul,Nat.mul_comm]
  let B := C*((((box m).card:ℝ))^((w+1:ℕ):ℝ)⁻¹+(box m).card)+1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hrest {t r β : ℕ → ℕ} {g e : ℕ → Ω → ℝ} (h : Ladder m q t r β g e) (l i : ℕ) :
      size (w+1) (r (l+i+1)) (rest m t β e l i) ≤
        B^i*∑ k ∈ range (i+1), size (w+1) (r (l+k+1)) (e (l+k+1)) := by
    induction i with
    | zero =>
      rw [pow_zero,one_mul,sum_range_one]
      rfl
    | succ i ih =>
      have hE := h.rest_bounded l i
      have hG := gather_bounded (t (l+i+1)) m hE
      have hr : 1 ≤ r (l+i+1) := (h.positive _).trans (h.wall _)
      have h₁ : size (w+1) (r (l+i+2)) (fromWall (β (l+i+2)) (gather (t (l+i+1)) m
          (rest m t β e l i))) ≤ (B-1)*size (w+1) (r (l+i+1)) (rest m t β e l i) := by
        refine (size_wall ((h.positive _).trans (h.wall _)) (h.wall _) hG w).trans ?_
        refine (hgather hr (h.spaced _) hE (h.rest_support l i) fun e he =>
          grid_cube he (by
            have h₇ := h.outer (l+i+1)
            change _ ≤ r (l+i+2) at h₇
            omega)).trans ?_
        have h₂ := size_order hE (show 1 ≤ w+1 by omega) (r (l+i+1))
        have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (box m).card)
        calc
          _ ≤ C*(((box m).card:ℝ)^((w+1:ℕ):ℝ)⁻¹*size (w+1) (r (l+i+1)) (rest m t β e l i)+
              (box m).card*size (w+1) (r (l+i+1)) (rest m t β e l i)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) hC.le
          _ = _ := by unfold B; ring
      have hsum : 0 ≤ ∑ k ∈ range (i+1), size (w+1) (r (l+k+1)) (e (l+k+1)) :=
        sum_nonneg fun _ _ => size_nonneg _ _ _
      have hlast := size_nonneg (w+1) (r (l+(i+1)+1)) (e (l+(i+1)+1))
      refine (size_add (hG.gibbsAverage _) (by omega) _).trans ((add_le_add h₁ le_rfl).trans ?_)
      rw [sum_range_succ _ (i+1)]
      have hB₁ : 0 ≤ B-1 := sub_nonneg.mpr hB
      have h₄ := mul_le_mul_of_nonneg_left ih hB₁
      have h₅ : (B-1)*(B^i*∑ k ∈ range (i+1), size (w+1) (r (l+k+1)) (e (l+k+1))) ≤
          B^(i+1)*∑ k ∈ range (i+1), size (w+1) (r (l+k+1)) (e (l+k+1)) := by
        rw [← mul_assoc,pow_succ']
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) ?_) hsum
        positivity
      have h₆ : size (w+1) (r (l+(i+1)+1)) (e (l+(i+1)+1)) ≤
          B^(i+1)*size (w+1) (r (l+(i+1)+1)) (e (l+(i+1)+1)) :=
        le_mul_of_one_le_left hlast (one_le_pow₀ hB)
      rw [mul_add]
      exact add_le_add (h₄.trans h₅) h₆
  refine ⟨B^j,by positivity,?_⟩
  intro t r β g e h l
  have hX := gather_bounded (t l) (extent m j) (h.bounded l)
  have hr : 1 ≤ r l := (h.positive _).trans (h.wall _)
  have hbound (σ : Ω) : |g (l+j+1) σ| ≤
      fromWall (β (l+j+1)) (gather (t l) (extent m j) (g l)) σ+rest m t β e l j σ := by
    rw [abs_of_nonneg (h.nonneg _ σ)]
    exact h.iterate l j σ
  refine (size_mono ((hX.gibbsAverage _).add (h.rest_bounded l j)) hbound (h.bounded _).1
    _ _).trans ((size_add (hX.gibbsAverage _) (by omega) _).trans (add_le_add ?_ (hrest h l j)))
  refine (size_wall ((h.positive _).trans (h.wall _)) (h.wall _) hX w).trans ?_
  rw [← hcard j]
  exact hgather hr (h.spaced _) (h.bounded l) (h.support l) fun e he =>
    grid_cube he (by have := h.outer_iterate l j; omega)

/-- Splitting at a height `τ`. -/
theorem size_split {X : Ω → ℝ} (hX : IsBoundedObservable X) {p w : ℕ} (hp : p ≤ w) (r : ℕ) {τ : ℝ}
    (hτ : 0 < τ) : size (p+1) r X^(p+1) ≤ τ^p*size 1 r X+τ^(p+1)*(size (w+1) r X/τ)^(w+1) := by
  rw [size_pow hX,size_one hX,div_pow,size_pow hX]
  have hpow (n : ℕ) : Integrable (fun σ => |X σ|^n) (freeCube r).toMeasure := by
    obtain ⟨B,hB⟩ := hX.2
    refine (integrable_const (B^n)).mono' (hX.1.abs.pow_const n).aestronglyMeasurable
      (.of_forall fun σ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) n
  have h₁ : Integrable (fun σ => |X σ|) (freeCube r).toMeasure := by
    simpa only [pow_one] using hpow 1
  have hpoint (σ : Ω) : |X σ|^(p+1) ≤ τ^p*|X σ|+τ^(p+1)*(|X σ|^(w+1)/τ^(w+1)) := by
    have hx := abs_nonneg (X σ)
    rcases le_total |X σ| τ with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h p) hx
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [← div_pow]
      have h₂ : 1 ≤ |X σ|/τ := (one_le_div hτ).mpr h
      calc
        _ = τ^(p+1)*(|X σ|/τ)^(p+1) := by rw [div_pow,mul_div_cancel₀ _ (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by omega)) (by positivity)
  refine (integral_mono (hpow _) ((h₁.const_mul _).add (((hpow _).div_const _).const_mul _))
    hpoint).trans_eq ?_
  rw [integral_add' (h₁.const_mul _) (((hpow _).div_const _).const_mul _),integral_const_mul,
    integral_const_mul,integral_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
