module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair.Distance

/-! Counting the two tangent grid coordinates of the second mark relative to the first one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

variable {a e : Tag f n}

def shell (A : Layout B f) (R W : ℕ) (a e : Tag f n) (t : ℕ) :=
  (grids A R W {a,e}).filter fun ξ => distance a e ξ = t

theorem shell_card (ha : a ∉ A.except n) (he : e ∉ A.except n) (R W t : ℕ) :
    #(shell A R W a e t) ≤ #(Box.grid 2 (Box.span R W)) * #(Box.grid 2 t) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun ξ => (ξ a,offset a e ξ)) ?_ ?_
  · intro ξ hξ
    obtain ⟨hg,hd⟩ := mem_filter.1 hξ
    have hv := (mem_sample.1 hg).1 a (mem_insert_self _ _)
    rw [grid,Box.height,ite_eq_right ha] at hv
    exact mem_product.2 ⟨hv,offset_mem (by simp) he hg hd⟩
  · intro ξ hξ η hη heq
    exact offset_injective (mem_filter.1 hξ).1 (mem_filter.1 hη).1 heq

def weight (t : ℕ) := 1 / ((t:ℝ)+1)^4

theorem weight_pos (t : ℕ) : 0 < weight t := by unfold weight; positivity

theorem shell_weight (hs : Rough.Scales g W R s) (ha : a ∉ A.except n) (he : e ∉ A.except n)
    (t : ℕ) :
    ∑ ξ ∈ shell A R W a e t, weight (distance a e ξ) ≤
      (2000 * (R/W:ℝ)^2) * (1/((t:ℝ)+1)^2) := by
  have hsum : ∑ ξ ∈ shell A R W a e t, weight (distance a e ξ) =
      ∑ _ξ ∈ shell A R W a e t, weight t := sum_congr rfl fun _ hξ =>
    congrArg weight (mem_filter.1 hξ).2
  rw [hsum,sum_const,nsmul_eq_mul]
  have h₁ := Box.grid_bound hs.w_one hs.le 2
  have h₂ : (#(Box.grid 2 t):ℝ) ≤ 12*((t:ℝ)+1)^2 := by
    rw [Box.card_grid]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have h₃ := Nat.cast_le (α := ℝ) |>.2 (shell_card ha he R W t)
  rw [Nat.cast_mul] at h₃
  refine (mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul h₁ h₂ (Nat.cast_nonneg _)
    (by positivity))) (weight_pos t).le).trans ?_
  unfold weight
  push_cast
  have hw : 0 < (W:ℝ) := by exact_mod_cast hs.w_one
  field_simp
  nlinarith [sq_nonneg (R:ℝ)]

theorem series (U : Finset ℕ) : ∑ t ∈ U, 1/((t:ℝ)+1)^2 ≤ 2 := by
  let f := fun t : ℕ => 2/((t:ℝ)+1)
  let m := U.sup id + 1
  have hU : U ⊆ range m := fun t ht => mem_range.2
    (Nat.lt_succ_of_le (show t ≤ U.sup id from le_sup (f := id) ht))
  refine (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => by positivity)).trans
    ((sum_le_sum (g := fun t => f t - f (t+1)) ?_).trans ?_)
  · intro t _
    unfold f
    push_cast
    field_simp
    linarith
  · rw [sum_range_sub']
    have : 0 ≤ f m := by unfold f; positivity
    have : f 0 = 2 := by simp [f]
    linarith

theorem weight_sum (hs : Rough.Scales g W R s) (ha : a ∉ A.except n) (he : e ∉ A.except n) :
    ∑ ξ ∈ grids A R W {a,e}, weight (distance a e ξ) ≤ 4000*(R/W:ℝ)^2 := by
  let U := (grids A R W {a,e}).image (distance a e)
  rw [← sum_fiberwise_of_maps_to (g := distance a e) (t := U) (fun _ hξ => mem_image_of_mem _ hξ)]
  refine (sum_le_sum fun t _ => shell_weight hs ha he t).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (series _) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair
end
