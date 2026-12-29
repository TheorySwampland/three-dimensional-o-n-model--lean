module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cutoff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Estimate a product by the product of two finite projections with uniform polynomial loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

theorem weighted_product (f : rapid hk) (hf : MemLp f.val 4 q.toMeasure)
    (g : Hilbert q) (hg : MemLp g 4 q.toMeasure) (hh : MemLp g 8 q.toMeasure) (m n : ℕ) :
    stageWeight m n * ‖product (error_four hk hf n) hg‖ ≤
      Real.sqrt (‖pack hk (2*m) f‖ * (2 * lpNorm f.val 4 q.toMeasure *
        lpNorm g 8 q.toMeasure ^ 2)) := by
  have hw := error_weight f (2*m) n
  rw [Meet.Reading.Orbit.weight,pow_mul,pow_right_comm] at hw
  have hd := product_error (error_four hk hf n) hg hh
  have h₁ := mul_le_mul_of_nonneg_right (error_four_lp hk hf n)
    (sq_nonneg (lpNorm g 8 q.toMeasure))
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (norm_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) lpNorm_nonneg) (sq_nonneg _)))]
  refine (mul_le_mul_of_nonneg_left (hd.trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (mul_nonneg
    (mul_nonneg (by norm_num) lpNorm_nonneg) (sq_nonneg _))

theorem product_local (S : Finset Site) (f g : Hilbert q) :
    let X := (source hk).localize S f
    let Y := (source hk).localize S g
    let a := fun x => (source hk).average S x f
    let b := fun x => (source hk).average S x g
    ⇑((Hilbert.tests q).expand S (a*b)) =ᵐ[q.toMeasure] ⇑X * ⇑Y := by
  intro X Y a b
  have h (f : Hilbert q) : ⇑((source hk).localize S f) =ᵐ[q.toMeasure]
      (fun x => (source hk).average S x f) ∘ S.restrict := by
    rw [Sample.localize_apply,Sample.projection]
    exact Meet.Terminal.evaluate_word q S _
  filter_upwards [Meet.Terminal.evaluate_word q S (a*b),h f,h g] with z hz hx hy
  rw [hz,Pi.mul_apply,show X z = _ from hx, show Y z = _ from hy]
  rfl

theorem product_residual (f g : Hilbert q)
    (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure) (n : ℕ) :
    ‖error hk n (product hf hg)‖ ≤
      ‖product (error_four hk hf n) hg‖ +
        ‖product (error_four hk hg n) (local_four hk (cubes.box n) f)‖ := by
  let S := cubes.box n
  let a := fun x => (source hk).average S x f
  let b := fun x => (source hk).average S x g
  let u := product (error_four hk hf n) hg
  let v := product (error_four hk hg n) (local_four hk S f)
  have he : product hf hg - (Hilbert.tests q).expand S (a*b) = u + v := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (product hf hg) ((Hilbert.tests q).expand S (a*b)),
      Lp.coeFn_add u v,product_ae hf hg,product_local (hk := hk) S f g,
      product_ae (error_four hk hf n) hg, product_ae (error_four hk hg n) (local_four hk S f),
      Lp.coeFn_sub f ((source hk).localize S f),Lp.coeFn_sub g ((source hk).localize S g)]
      with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    change u z = _ at h₅
    change v z = _ at h₆
    change error hk n f z = _ at h₇
    change error hk n g z = _ at h₈
    rw [h₁,h₂,Pi.sub_apply,Pi.add_apply,h₃,h₄,h₅,h₆,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
      Pi.mul_apply,h₇,h₈,Pi.sub_apply,Pi.sub_apply]
    ring
  refine le_trans ?_ ((congrArg norm he).le.trans (norm_add_le u v))
  unfold error
  rw [Sample.localize_apply]
  exact (source hk).best S (a*b) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
