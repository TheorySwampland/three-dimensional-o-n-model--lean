module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the true posterior expansion on a bounded small cylinder.
The signed row is introduced only after the true law has averaged
its own posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Variation (predict predict_bound)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Reverse (Test lift)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {s n a b k r m : ℕ} {B D E y : ℝ} {F G : Reverse.Row A s}
    {K : Channel (width m) A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

theorem Near.mono (h : Near hp F a D) (ha : a ≤ b) (hD : 0 ≤ D) (he : D ≤ E) :
    Near hp F b E := by
  intro n hn f hf
  refine (h n hn f hf).trans ?_
  exact mul_le_mul he (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) ha)
    (by positivity) (hD.trans he)

theorem local_read (hc : Meet.Mixing.Interior K)
    (hf : Near hp F a D) (hg : Near hq G a E) (ht : K.push p = q)
    (hG : Dual.Priced z k a B G) (hk : 0 < k) (hB : 0 ≤ B)
    (hn : n ≤ s) (X Y : Test A n) (hx : ∀ x, |X x| ≤ 1)
    (he : Moment (table z hz (box n)) k y
      (predict hp (Critical.Cut.box_subset (le_combine n m)) (Meet.Terminal.support hc n) X - Y)) :
    |F (lift hn X) - G (lift hn Y)| ≤ (D + E + B*y)*(1+n)^a := by
  let W := predict hp (Critical.Cut.box_subset (le_combine n m)) (Meet.Terminal.support hc n) X
  have hW : ∀ x, |W x| ≤ 1 := predict_bound hp (Critical.Cut.box_subset (le_combine n m)) (Meet.Terminal.support hc n) hx
  have h₁ := hf n hn X hx
  have h₂ := hg n hn W hW
  have hm : average hq n W = average hp n X := by
    have h := LinearMap.congr_fun (response_base hc hp hq ht n 0) X
    rw [LinearMap.comp_apply,response_apply,posterior_zero] at h
    exact h
  rw [hm,abs_sub_comm] at h₂
  have h₃ : |G (lift hn W) - G (lift hn Y)| ≤ B*(1+n)^a*y := by
    rw [← map_sub,← map_sub]
    exact (hG n hn _).trans (mul_le_mul_of_nonneg_left
      ((Ring.moment_iff hz hk _).mp he) (by positivity))
  refine (abs_sub_le _ (G (lift hn W)) _).trans ((add_le_add
    ((abs_sub_le _ (average hp n X) _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
