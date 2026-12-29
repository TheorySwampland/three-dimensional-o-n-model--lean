module

public import UniqueCFT.Entropy.Loop.Corner.RightAngle
import Mathlib.Tactic.Linarith

/-! A half-infinite step under a downward graph. The rotated front reads
the right edge first and the left edge last. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b L r w t e d K : ℝ}

def height (r t e x : ℝ) := if x < -r then t else e

def D (L r w t e : ℝ) := {z : ℂ | -L < z.re ∧ z.re < w ∧ z.im < height r t e z.re}

def p (S : Finset Sweep.Site → ℝ) (L r w t e x : ℝ) :=
  inside S (D L r w t e) (Complex.mk x (height r t e x))

theorem measurable_height (r t e : ℝ) : Measurable (height r t e) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

theorem measurable_D (L r w t e : ℝ) : MeasurableSet (D L r w t e) :=
  (measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      (measurableSet_lt Complex.measurable_im ((measurable_height r t e).comp Complex.measurable_re)))

theorem measurable_p (S : Finset Sweep.Site → ℝ) (L r w t e : ℝ) :
    Measurable (p S L r w t e) :=
  measurable_inside S (K := fun _ => D L r w t e) (measurable_snd (measurable_D _ _ _ _ _))
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_id'.prodMk (measurable_height _ _ _)))

theorem integrable_p (hb : SiteBound S b) (L r w t e u v : ℝ) :
    IntegrableOn (p S L r w t e) (Ioo u v) :=
  Integrable.of_bound (measurable_p S _ _ _ _ _).aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hb _ _)

theorem mono (hs : Submodular S) (hb : SiteBound S b) (L r t e x : ℝ) (h : w ≤ d) :
    p S L r d t e x ≤ p S L r w t e x :=
  inside_antitone hs hb (measurable_D _ _ _ _ _) (measurable_D _ _ _ _ _)
    (fun _ hx => ⟨hx.1,hx.2.1.trans_le h,hx.2.2⟩) _

def graph (r w t e y : ℝ) := height r t e (w-y)

theorem untied (L r w t e : ℝ) : UntiedFront (L+w) (graph r w t e) := by
  filter_upwards with y
  let z := Complex.mk (-graph r w t e y) (-y)
  filter_upwards [ae_avoid_line z 1 0 (-t) (.inl one_ne_zero),
    ae_avoid_line z 1 0 (-e) (.inl one_ne_zero)] with a ha hb i hi
  intro _ _
  change (z + rotation a (embed i)).re ≠ -graph r w t e (-(z + rotation a (embed i)).im)
  unfold graph height
  split
  · simpa using ha i hi
  simpa using hb i hi

theorem turn (S : Finset Sweep.Site → ℝ) (L r w t e x : ℝ) :
    p S L r w t e x = rootCost S (front (L+w) (graph r w t e))
        (Complex.mk (-graph r w t e (w-x)) (-(w-x))) := by
  let a := -Circle.exp (π/2)
  have coords (z : ℂ) : rotation a z + (w:ℂ) = Complex.mk (w+z.im) (-z.re) := by
    apply Complex.ext <;>
      simp [a,rotation_apply,Circle.coe_neg,Circle.coe_exp,add_comm]
  have he (z : ℂ) : rotation a z + (w:ℂ) ∈ D L r w t e ↔
      z ∈ front (L+w) (graph r w t e) := by
    rw [coords]
    simp only [D,front,mem_ofPred_eq,mem_Ioo,graph,sub_neg_eq_add]
    refine ⟨fun h => ⟨⟨?_,?_⟩,?_⟩,fun h => ⟨?_,?_,?_⟩⟩ <;> linarith
  have h := inside_motion S a (w:ℂ) he
    (Complex.mk (-graph r w t e (w-x)) (-(w-x)))
  rw [coords] at h
  change inside S _ (Complex.mk (w + -(w-x)) (- -graph r w t e (w-x))) = _ at h
  rw [show w + -(w-x) = x by ring,neg_neg,graph,sub_sub_cancel] at h
  rw [graph,sub_sub_cancel]
  exact h

theorem total (hs : StripEntropy S b) (h : 0 < L+w) (r t e : ℝ) :
    (∫ x in Ioo (-L) w, p S L r w t e x) = stripRate S (L+w) := by
  have ht := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := L+w)
    (p S L r w t e) w
  rw [show w - (L+w) = -L by ring,sub_zero,intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_of_le (by linarith : -L ≤ w)] at ht
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← ht,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hm : Measurable (graph r w t e) :=
    (measurable_height r t e).comp (measurable_const.sub measurable_id')
  have hb : ∃ B, ∀ y ∈ Ioo 0 (L+w), |graph r w t e y| ≤ B := by
    refine ⟨max |t| |e|,fun y _ => ?_⟩
    unfold graph height
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  refine (integral_congr_ae ?_).trans (front_integral hs h hm hb (untied _ _ _ _ _))
  filter_upwards with y
  simpa only [sub_sub_cancel] using turn S L r w t e (w-y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase
end
