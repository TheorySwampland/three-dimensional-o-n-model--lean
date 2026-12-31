module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Correction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A high contrast moment prices the clipped law on every subpanel,
including tests declared on a larger panel and then cropped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset Reference Meet.Reading Meet.Clipping
open Meet.Correction (signed)
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {a b k s n : ℕ} {B C D : ℝ}

theorem panelAt_sub (s : ℕ) (d e : Actual.Test.Dual A) :
    panelAt s (d-e) = panelAt s d - panelAt s e := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sub_apply,panelAt_apply,panelAt_apply,panelAt_apply,_root_.sub_apply]

theorem panel_price (s : ℕ) (d : Actual.Test.Dual A) (hB : 0 ≤ B)
    (h : ∀ n (f : Test A n), (∀ x, |f x| ≤ 1) →
      |d ((Actual.Test.tests A).expand (box n) f)| ≤ B*(1+n)^a) :
    Actual.Test.Spatial (extend (panelAt s d)) a B := by
  refine Actual.Test.Spatial.of_unit hB fun n f hf => ?_
  rw [extend_apply]
  rcases le_total n s with hn | hn
  · rw [crop_lift (cube_bound n) hn,panelAt_lift]
    exact h n _ fun _ => hf _
  rw [panelAt_apply]
  refine (h s _ ?_).trans ?_
  · intro x
    rw [crop_expand]
    exact hf _
  gcongr

variable [MeasurableSpace A] [BorelSpace A] {p q : Letters A}
    (Q : Sample (Actual.Test.tests A) q) (P : Sample (Actual.Test.tests A) p)
    {w : ℕ → ℝ} (H : (Q.tower p cubes).Control w C)

theorem panel_bias (hD : 0 ≤ D)
    (h : ∀ j, ((Q.tower p cubes).law (j+1)).moment k ≤ ((1+(j:ℝ))^a*D)^k)
    (s : ℕ) : Actual.Test.Spatial (extend (panelAt s (signed Q H - P.law)))
      (a*k+1) (4*3^k*D^k) := by
  refine panel_price s _ (by positivity) fun n f hf => ?_
  rw [_root_.sub_apply,← P.total_average (box n)]
  simp_rw [P.average_expand (show box n ⊆ box n from le_rfl)]
  refine (Meet.Correction.bias Q H (N := n+1) (f := f) hf k).trans ?_
  have hb : ∑ j ∈ range (n+1), ((Q.tower p cubes).law (j+1)).moment k ≤
      (1+n)*((1+(n:ℝ))^a*D)^k := by
    refine (sum_le_sum (g := fun _ => ((1+(n:ℝ))^a*D)^k) ?_).trans_eq ?_
    · intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      refine (h j).trans ?_
      gcongr
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [pow_succ,pow_mul,mul_pow]
  ring

theorem clipped_remainder (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {H : ((Actual.Test.sample q hq).tower p cubes).Control w C}
    {F : Row A s} {m : ℕ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (h : ∀ j, (((Actual.Test.sample q hq).tower p cubes).law (j+1)).moment k ≤
      ((1+(j:ℝ))^a*D)^k)
    (hr : Cost q m b B (panelAt s H.correction - F)) :
    Actual.Test.Spatial
      ((Actual.Test.sample p hp).law - (Actual.Test.sample q hq).law - extend F)
      (max b (a*k)+1) (4/(1+s)+B+4*3^k*D^k) := by
  let P := Actual.Test.sample p hp
  let Q := Actual.Test.sample q hq
  let e := signed Q H - P.law
  have h₁ := panel_bias Q P H hD h s
  let G := F - panelAt s e
  have hh : panelAt s (P.law-Q.law) - G = panelAt s H.correction - F := by
    unfold G e signed
    rw [panelAt_sub,panelAt_sub,show panelAt s (Q.law + H.correction) =
      panelAt s Q.law + panelAt s H.correction from rfl]
    abel
  have h₂ := remainder hp hq (F := G) hB
    (show Cost q m (max b (a*k)) B (panelAt s (P.law-Q.law) - G) by
      rw [hh]
      exact hr.mono hB le_rfl (le_max_left _ _) le_rfl)
  change Actual.Test.Spatial (P.law-Q.law-extend F) _ _
  rw [show P.law-Q.law-extend F = P.law-Q.law-extend G-extend (panelAt s e) by
    unfold G; rw [map_sub]; abel]
  apply h₂.sub
  intro n
  refine (h₁ n).trans ?_
  have hm : a*k+1 ≤ max b (a*k)+1 := Nat.succ_le_succ (le_max_right _ _)
  gcongr
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
