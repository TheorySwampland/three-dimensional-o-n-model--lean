module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Lateral
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The potentials of a large cell against the sums of those of small
cells. Turns and short moves agree up to moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem shift_preserving (hν : IsFreeBoundaryState betaChi ν) (v : Site) :
    MeasurePreserving (StatisticalMechanics.shift (N := 2) v) ν.toMeasure ν.toMeasure :=
  (Threshold.state_of_free hν).stationary v

theorem front_count (n : ℕ) (j : Fin 3) : ∑ _u ∈ front n j, |(1:ℝ)| ≤ (2*(n:ℝ)+1)^3 := by
  rw [abs_one,sum_const,nsmul_eq_mul,mul_one]
  have h : (front n j).card ≤ (2*n+1)^3 := (card_filter_le _ _).trans (box_card n).le
  exact_mod_cast h

theorem combine_cast (n m : ℕ) : 2*((Tree.combine n m : ℕ):ℤ)+1 = (((2*n+1)*(2*m+1) : ℕ):ℤ) := by
  exact_mod_cast width_combined n m

theorem turn_merge (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (e : Fin 3 → Bool) (j : Fin 3), 1 ≤ m → Tame ν.toMeasure C fun σ =>
      turnGen (Tree.combine n m) e j σ - ∑ u ∈ front n j,
        turnGen m e j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) := by
  obtain ⟨C,hC,hx⟩ := tame_plate hν 4 (13*n+7)
  refine ⟨fun k => (2*(n:ℝ)+1)^3*C k,fun k => mul_nonneg (by positivity) (hC k),fun m e j hm => ?_⟩
  by_cases he : e j = true
  · simp only [turnGen,he,ite_true,sum_const_zero,sub_zero]
    exact Tame.zero fun k => mul_nonneg (by positivity) (hC k)
  have hf : e j = false := by simpa using he
  let s := 2*m+1
  let S := (2*n+1)*s
  let g := ori e j.val
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hn₀ : (0:ℤ) ≤ n*s := by positivity
  have hSz : (S:ℤ) = 2*(n*s)+s := by simp only [S]; push_cast; ring
  have hsz : 2*(m:ℤ)+1 = (s:ℤ) := by simp only [s]; push_cast; ring
  have hbig (σ : Ω) : turnGen (Tree.combine n m) e j σ = ∑ u ∈ front n j,
      plate g (seenFrom (rimEnd g (6*(S:ℕ))) s u) j (-(6*(S:ℤ))+n*s) (6*(S:ℤ)+n*s) (first m)
        (fun k => first m k + s) (first m j) (StatisticalMechanics.shift (node s 0 u) σ) := by
    have h := plate_front g (rimEnd g (6*(S:ℕ))) (first m) n s j (-(6*(S:ℤ))) (6*S) (first m j - n*s) σ
    rw [sub_add_cancel] at h
    rw [← h]
    simp only [turnGen,hf,Bool.false_eq_true,ite_false,combine_cast,width_combined,first_combine]
    rfl
  have hsmall : turnGen m e j = plate g (rimEnd g (6*s)) j (-(6*(s:ℤ))) (6*s) (first m)
      (fun k => first m k + s) (first m j) := by
    simp only [turnGen,hf,Bool.false_eq_true,ite_false,hsz]
    rfl
  have hl : Near 4 s (first m) := fun k => by
    have := near_first m k
    push_cast
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have hr : Near 4 s fun k => first m k + (s:ℤ) := fun k => by
    have := near_first m k
    push_cast
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have ho : Out g 4 (13*n+7) s (rimEnd g (6*s)) := fun k => by
    have := out_rim g s k
    push_cast at this ⊢
    split_ifs at this ⊢ <;> constructor <;> linarith only [this.1,this.2,hn₀,hs₀]
  have hs := Tame.sum (μ := ν.toMeasure) (front n j) (w := fun _ => (1:ℝ)) hC (front_count n j)
    fun u hu => (hx g s (first m) (fun k => first m k + s) (seenFrom (rimEnd g (6*(S:ℕ))) s u)
      (rimEnd g (6*s)) j (-(6*(S:ℤ))+n*s) (-(6*(s:ℤ))) (6*(S:ℤ)+n*s) (6*s) (first m j) (by omega)
      (fun k => by omega) hl hr (out_seen g (front_size hu)) ho (hl j)
      (by rw [hSz]; push_cast; constructor <;> linarith only [hn₀,hs₀])
      (by push_cast; constructor <;> linarith only [hn₀,hs₀])
      (by rw [hSz]; push_cast; constructor <;> linarith only [hn₀,hs₀])
      (by push_cast; constructor <;> linarith only [hn₀,hs₀])).comp
        (shift_preserving hν (node s 0 u))
  convert hs using 2 with σ
  rw [hbig,hsmall,← sum_sub_distrib]
  exact sum_congr rfl fun u _ => (one_mul _).symm

/-- The short moves of the large cell. -/
@[expose] def shortLeg (n m : ℕ) (i : Choice m) (j : Fin 3) : Ω → ℝ :=
  lane i.1 (rimEnd i.1 (6*(((2*n+1)*(2*m+1) : ℕ):ℤ))) ((2*n+1)*(2*m+1)) j
    (stage (first (Tree.combine n m)) (bias i) j.val) (bias i j)

theorem leg_merge (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (i : Choice m) (j : Fin 3), 1 ≤ m → Tame ν.toMeasure C fun σ =>
      shortLeg n m i j σ - ∑ u ∈ front n j,
        legGen m i j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) := by
  obtain ⟨C,hC,hx⟩ := tame_out hν 4 (13*n+7)
  refine ⟨fun k => (2*(n:ℝ)+1)^3*C k,fun k => mul_nonneg (by positivity) (hC k),fun m i j hm => ?_⟩
  let s := 2*m+1
  let x := stage (first m) (bias i) j.val
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hn₀ : (0:ℤ) ≤ n*s := by positivity
  have hsz : 2*(m:ℤ)+1 = (s:ℤ) := by simp only [s]; push_cast; ring
  have hstage : stage (first (Tree.combine n m)) (bias i) j.val = fun k => x k - n*s := by
    funext k
    simp only [first_combine,stage,x]
    split_ifs <;> ring
  have hxn (k : Fin 3) := near_stage i j.val k
  have hl : Near 4 s x := fun k => by
    have := hxn k
    push_cast at this ⊢
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have hr : Near 4 s (update (fun k => x k + s) j (x j + bias i j)) := fun k => by
    by_cases hk : k = j
    · have h₁ : x j + bias i j = base i j := by
        simp only [x,stage_self,bias]
        ring
      have h₂ := near_base i j
      rw [hk,update_self,h₁]
      push_cast at h₂ ⊢
      constructor <;> linarith only [h₂.1,h₂.2,hs₀,hsz]
    · have := hxn k
      rw [update_of_ne hk]
      push_cast at this ⊢
      constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have ho : Out i.1 4 (13*n+7) s (rimEnd i.1 (6*s)) := fun k => by
    have := out_rim i.1 s k
    push_cast at this ⊢
    split_ifs at this ⊢ <;> constructor <;> linarith only [this.1,this.2,hn₀,hs₀]
  have hs := Tame.sum (μ := ν.toMeasure) (front n j) (w := fun _ => (1:ℝ)) hC (front_count n j)
    fun u hu => (hx i.1 s x _ (seenFrom (rimEnd i.1 (6*((2*n+1)*s : ℕ))) s u) (rimEnd i.1 (6*s)) (by omega)
      hl hr (out_seen i.1 (front_size hu)) ho).comp (shift_preserving hν (node s 0 u))
  convert hs using 2 with σ
  have h₁ : shortLeg n m i j σ = ∑ u ∈ front n j, lane i.1
      (seenFrom (rimEnd i.1 (6*((2*n+1)*s : ℕ))) s u) s j x (bias i j)
        (StatisticalMechanics.shift (node s 0 u) σ) := by
    rw [shortLeg,hstage]
    exact lane_front i.1 _ x n s j (bias i j) σ
  have h₂ : legGen m i j = lane i.1 (rimEnd i.1 (6*s)) s j x (bias i j) := by
    simp only [legGen,hsz]
    rfl
  rw [h₁,h₂,← sum_sub_distrib]
  exact sum_congr rfl fun u _ => (one_mul _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
