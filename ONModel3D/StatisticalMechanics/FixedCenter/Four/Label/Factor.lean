module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Column
import Mathlib.Tactic

/-! Isolate the single cutoff that varies along a splice. The remaining
factors are precisely the weights at the zero path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}

theorem prod_change_one {ι : Type} [DecidableEq ι] {S : Finset ι}
    {f g : ι → ℝ} {k : ι} {z : ℝ} (hk : k ∈ S) (he : f k = z * g k)
    (ho : ∀ l ∈ S, l ≠ k → f l = g l) : ∏ l ∈ S, f l = z * ∏ l ∈ S, g l := by
  have hu := prod_congr (s₂ := S.erase k) rfl (fun l hl =>
    ho l (mem_erase.mp hl).2 (mem_erase.mp hl).1)
  rw [← mul_prod_erase _ f hk,← mul_prod_erase _ g hk,he,hu,mul_assoc]

theorem weight_setColumn (hR : 0 < R) (ω : World N V E m) (hi : i.1.1.1 ∈ I)
    (w : Clip.Column m) :
    Clip.weight R (Fill.indices I) (setColumn ω i w).2 =
      Clip.χ R w () * Clip.weight R (Fill.indices I) (setColumn ω i 0).2 := by
  refine prod_change_one ((Fill.mem_indices i).mpr hi) ?_ ?_
  · simp only [setColumn,Clip.χ_splice,Clip.χ_zero _ _ hR,mul_one]
  intro l _ hl
  simp only [setColumn,Clip.χ_splice_other _ _ hl]

omit [DecidableEq E] in
theorem keep_eq_weight (R : ℝ) (h : Eligible C K n ω.1 e) :
    keep C K R n ω e = Clip.weight R (Fill.indices {e}) ω.2 :=
  ite_eq_left h

omit [DecidableEq E] in
theorem keep_eq_zero (R : ℝ) (h : ¬Eligible C K n ω.1 e) : keep C K R n ω e = 0 :=
  ite_eq_right h

theorem keep_setColumn (hR : 0 < R) (C K : ℝ) (n : Flow (Side E)) (ω : World N V E m)
    (i : Index E) (w : Clip.Column m) :
    keep C K R n (setColumn ω i w) i.1.1.1 =
      Clip.χ R w () * keep C K R n (setColumn ω i 0) i.1.1.1 := by
  by_cases he : Eligible C K n ω.1 i.1.1.1
  · rw [keep_eq_weight (ω := setColumn ω i w) R he,keep_eq_weight (ω := setColumn ω i 0) R he]
    exact weight_setColumn (i := i) hR ω (mem_singleton_self _) w
  rw [keep_eq_zero (ω := setColumn ω i w) R he,keep_eq_zero (ω := setColumn ω i 0) R he,mul_zero]

theorem keep_other (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m)
    (he : e ≠ i.1.1.1) (w : Clip.Column m) :
    keep C K R n (setColumn ω i w) e = keep C K R n ω e := by
  by_cases hu : Eligible C K n ω.1 e
  · rw [keep_eq_weight (ω := setColumn ω i w) R hu,keep_eq_weight R hu]
    unfold Clip.weight
    refine prod_congr rfl fun l hl => ?_
    have hl' : l ≠ i := fun h => he ((mem_singleton.mp ((Fill.mem_indices _).mp hl)).symm.trans
      (congrArg (fun k : Index E => k.1.1.1) h))
    exact Clip.χ_splice_other _ _ hl' _
  rw [keep_eq_zero (ω := setColumn ω i w) R hu,keep_eq_zero R hu]

theorem prob_setColumn [Fintype E] (hR : 0 < R) (C K : ℝ) (n : Flow (Side E))
    (ω : World N V E m) (hi : i.1.1.1 ∉ I) (w : Clip.Column m) :
    prob C K R n (setColumn ω i w) I =
      Clip.χ R w () * prob C K R n (setColumn ω i 0) I := by
  refine prod_change_one (mem_univ i.1.1.1) ?_ ?_
  · rw [ite_eq_right hi,ite_eq_right hi,keep_setColumn hR]
  intro e _ he
  simp only [keep_other _ _ _ _ _ he]

theorem fill_setColumn (G : Graph N V E) (hR : 0 < R) (Δ C : ℝ)
    (ω : World N V E m) (hi : i.1.1.1 ∈ I) (w : Clip.Column m) :
    Fill.worldWeight G Δ C R I (setColumn ω i w) =
      Clip.χ R w () * Fill.worldWeight G Δ C R I (setColumn ω i 0) := by
  rw [Fill.worldWeight,Fill.worldWeight,Clip.normalized,Clip.normalized,
    weight_setColumn hR _ hi, mul_div_assoc,mul_left_comm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
