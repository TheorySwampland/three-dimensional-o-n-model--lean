module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Center the limiting score in its own output law. Its one scalar
offset works at all translated sites and in all receiving boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Meet.Restart.Layer (translate)
open Tier (Slim)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {k n : ℕ} {d D : ℝ} {X Y : Hilbert q}

def fluctuation (hq : ∀ S x, 0 < entries q S x) (V : Hilbert q) : Hilbert q :=
  V - (Hilbert.sample q hq).law V • (Hilbert.tests q).one

theorem mean_zero (hq : ∀ S x, 0 < entries q S x) (V : Hilbert q) :
    (Hilbert.sample q hq).law (fluctuation hq V) = 0 := by
  rw [fluctuation,map_sub,map_smul,(Hilbert.sample q hq).law_one,smul_eq_mul,mul_one,sub_self]

theorem centered_word (hq : ∀ S x, 0 < entries q S x) (f : Word A n → ℝ) :
    fluctuation hq ((Hilbert.tests q).expand (box n) f) = Passage.centered q n f := by
  rw [fluctuation,← Meet.Fisher.expand_mean hq f,← Feedback.expand_one q (box n),
    Contact.expand_smul,(Hilbert.tests q).expand_sub]
  exact congrArg _ (funext fun x => by rw [Pi.sub_apply,mul_one,sub_eq_add_neg]; rfl)

theorem constant_bound (hq : ∀ S x, 0 < entries q S x) (hk : 2 ≤ k)
    (hv : NormLE q k D X) :
    NormLE q k D ((Hilbert.sample q hq).law X • (Hilbert.tests q).one) := by
  have ha := (Hilbert.law_bound q hq X).trans
    ((Meet.Reading.Orbit.Moment.two_le hk hv.1).trans hv.2)
  rw [← Feedback.expand_one q (box 0),Contact.expand_smul]
  exact (Moment.uniform (f := fun _ : Word A 0 => (Hilbert.sample q hq).law X * 1)
    (Meet.Taylor.table q hq (box 0)) k
    ((abs_nonneg _).trans ha) (fun _ => by simpa only [mul_one] using ha)).expand (by omega)

theorem centered_norm (hq : ∀ S x, 0 < entries q S x) (hk : 2 ≤ k)
    (h : NormLE q k D (X - Y)) :
    NormLE q k (2*D) (fluctuation hq X - fluctuation hq Y) := by
  have he : fluctuation hq X - fluctuation hq Y = fluctuation hq (X-Y) := by
    simp only [fluctuation,map_sub,sub_smul]
    abel
  rw [he,two_mul]
  exact h.sub (constant_bound hq hk h) (by omega)

theorem centered_slim {hq : ∀ S x, 0 < entries q S x} (hk : 2 ≤ k)
    (h : Slim hq k d D X) : Slim hq k d (2*D) (fluctuation hq X) := by
  rw [two_mul]
  refine ⟨NormLE.sub h.whole (constant_bound hq hk h.whole) (by omega),fun r => ?_⟩
  have he (s : ℕ) : Tier.lo hq s (Hilbert.tests q).one = (Hilbert.tests q).one := by
    rw [← Feedback.expand_one q (box s)]
    exact fixed_expand hq _ s le_rfl
  rw [fluctuation,map_sub,map_sub,map_smul,map_smul,he,he,sub_sub_sub_cancel_right]
  exact (h.step r).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right h.nonneg) (Real.exp_pos _).le)

theorem shifted_constant (hq : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (i : Site) (f : Word A n → ℝ) (X : Hilbert q) :
    ⟪(Hilbert.tests q).expand (box n) f, translate hh i (fluctuation hq X)⟫ =
      ⟪(Hilbert.tests q).expand (box n) f, translate hh i X⟫ -
        (Hilbert.sample q hq).law X * ∑ y, entries q (box n) y * f y := by
  rw [fluctuation,map_sub,map_smul,Meet.Restart.Layer.translate_one,inner_sub_right,
    real_inner_smul_right,← Feedback.expand_one q (box n),Contact.expand_pair]
  simp only [mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
