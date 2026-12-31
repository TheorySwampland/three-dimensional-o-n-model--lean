module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a posterior coefficient against a signed row at the outer
panel. Truncating the posterior to a smaller panel has exponentially
small cost after its inner test fits the comparison range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual

open Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Meet.Taylor (table)
open Actual.Update.Ring (Accurate input span moment_iff)
open Reverse (Test Row Cost normAt lift mass)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s M n k a d R : ℕ} {δ D B c ρ : ℝ} {H : Layers A} {F : Row A s}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

def reading (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H : Layers A) (F : Row A s) :=
  F.comp (response hc hq s d (fun _ => H))

theorem reading_apply (f : Test A s) :
    reading hc hq d H F f = F (posterior hc hq s d H f) := rfl

theorem reading_one : reading hc hq (d+1) H F 1 = 0 := by
  rw [reading_apply,posterior_constant,map_zero]

theorem reading_tail (hp : Priced z k a B F) (hB : 0 ≤ B)
    (hk : 0 < k) (hc' : 0 < c) (hρ : 2*c ≤ ρ)
    (hn : n ≤ M) (hs : M ≤ s)
    (hr : ∀ j, M ≤ j → j < s → 1 ≤ j ∧ span d*n ≤ j ∧ Accurate hc hq hz H d k j ρ)
    (f : Test A n) :
    |reading hc hq d H F (lift (hn.trans hs) f) -
      F (lift hs (posterior hc hq M d H (lift hn f)))| ≤
      B*(2^a*mass a c*exp (-(c*M)))*normAt q (input d k) f := by
  let G := (reading hc hq d H F).comp (lift (hn.trans hs)) -
    (reading hc hq d H (F.comp (lift hs))).comp (lift hn)
  refine unit hq ((Ring.input_two d hk).trans (Ring.input_le d k)) G (fun g hg => ?_) f
  let u := fun j (h : n ≤ j) => posterior hc hq j d H (lift h g)
  refine tail hp hB hc' hρ hn hs u (fun j hj hj' h => ?_)
  obtain ⟨h₁,h₂,h₃⟩ := hr j hj hj'
  have he := (h₃ (j+1) (Nat.le_succ _) (by omega)).2 n h₂ h g hg
  exact (moment_iff hz hk _).mp he

variable [Nonempty A]

include hz in
theorem reading_start (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H)
    (hp : Priced z k a B F) (hB : 0 ≤ B) (hn : n ≤ M) (hs : M ≤ s)
    (hm : M ≤ R + span d*n) (f : Test A n) :
    |F (lift hs (posterior hc hq M d H (lift hn f)))| ≤
      B*(initial m d R a D*(1+n)^(a+3*d))*normAt q (input d k) f := by
  refine (hp _ hs _).trans ((mul_le_mul_of_nonneg_left
    (Ring.posterior_price hc hq hz hh ht hk hδ hD hf hn f) (by positivity)).trans ?_)
  rw [← mul_assoc, mul_assoc B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (initial_bound m a hD hm) hB) (Reverse.normAt_nonneg _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual
end
