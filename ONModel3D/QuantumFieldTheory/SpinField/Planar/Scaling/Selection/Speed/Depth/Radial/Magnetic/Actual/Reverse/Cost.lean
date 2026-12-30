module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A signed row is priced on all subboxes by a single input moment
and a polynomial in their radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
variable {p : Letters A} {k a M i : ℕ} {B C R D c ω d : ℝ} {F : Row A s}

structure Cost (p : Letters A) (k a : ℕ) (B : ℝ) (F : Row A s) : Prop where
  zero : F 1 = 0
  bound : ∀ N (h : N ≤ s) (f : Test A N), |F (lift h f)| ≤ B*(1+N)^a*normAt p k f

theorem Cost.mono (h : Cost p k a B F) {k' a' : ℕ}
    (hB : 0 ≤ B) (hk : k ≤ k') (ha : a ≤ a') (hD : B ≤ D) : Cost p k' a' D F := by
  refine ⟨h.zero,fun N hn f => (h.bound N hn f).trans ?_⟩
  exact mul_le_mul (mul_le_mul hD (pow_le_pow_right₀
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) ha) (by positivity) (hB.trans hD))
    (normAt_mono p hk f) (normAt_nonneg _ _ _) (mul_nonneg (hB.trans hD) (by positivity))

theorem Cost.add {G : Row A s} (h : Cost p k a B F) (h' : Cost p k a D G) :
    Cost p k a (B+D) (F+G) := by
  refine ⟨by rw [LinearMap.add_apply,h.zero,h'.zero,add_zero],fun N hn f => ?_⟩
  rw [LinearMap.add_apply,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.bound N hn f) (h'.bound N hn f))

theorem Cost.start (hF : Cost p k a B F) (h : N ≤ M) (hs : M ≤ s) (f : Test A N) (i : ℕ) :
    |F (lift hs (Spatial.clipped hc hκ hq h f i))| ≤
      B*(1+M)^a * normAt p k (centered hc hκ hq h i f) := by
  have he : F (lift hs (centered hc hκ hq h i f)) =
      F (lift hs (Spatial.clipped hc hκ hq h f i)) := by
    rw [centered,LinearMap.sub_apply,map_sub,map_sub,average_apply,map_smul,map_smul]
    have h₁ : lift hs (1 : Test A M) = 1 := rfl
    rw [h₁,hF.zero,smul_zero,sub_zero]
    rfl
  rw [← he]
  exact hF.bound _ _ _

theorem Cost.telescope (hF : Cost p k a B F) (h : N ≤ s) (hm : N ≤ M) (hs : M ≤ s)
    (f : Test A N) (i : ℕ) (hB : 0 ≤ B) (h₀ : normAt p k (centered hc hκ hq hm i f) ≤ R)
    {u : ℕ → ℝ}
    (hu : ∀ j (hj : M ≤ j), j < s → normAt p k (band hc hκ hq (hm.trans hj) i f) ≤ u j) :
    |F (Spatial.clipped hc hκ hq h f i)| ≤
      B*(1+M)^a*R+∑ j ∈ Ico M s, B*(1+((j+1:ℕ):ℝ))^a*u j := by
  have he (l : ℕ) (hl : M ≤ l) (hl' : l ≤ s) :
      |F (lift hl' (Spatial.clipped hc hκ hq (hm.trans hl) f i))| ≤
        B*(1+M)^a*R+∑ j ∈ Ico M l, B*(1+((j+1:ℕ):ℝ))^a*u j := by
    induction l, hl using Nat.le_induction with
    | base =>
      rw [Ico_self,sum_empty,add_zero]
      exact (hF.start hc hκ hq hm hl' f i).trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
    | succ l hl ih =>
      have heq : lift hl' (Spatial.clipped hc hκ hq (hm.trans (Nat.le_succ_of_le hl)) f i) =
          lift (Nat.le_of_succ_le hl') (Spatial.clipped hc hκ hq (hm.trans hl) f i) +
          lift hl' (band hc hκ hq (hm.trans hl) i f) := by
        rw [band_apply,map_sub,lift_lift,add_sub_cancel]
      rw [heq,map_add,sum_Ico_succ_top hl,← add_assoc]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega))
        ((hF.bound _ hl' _).trans (mul_le_mul_of_nonneg_left (hu l hl hl') (by positivity))))
  exact he s hs le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
