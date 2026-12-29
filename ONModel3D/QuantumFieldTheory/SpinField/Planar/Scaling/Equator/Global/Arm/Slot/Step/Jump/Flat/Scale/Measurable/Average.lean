module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Measurable.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Row

/-! Both orientations of each interval integral vary measurably in the full
set of parameters, even when the observation window reverses orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Measure

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {X : Type*} [MeasurableSpace X]

theorem integral_Ioc {g : X → ℝ → ℝ} {a b : X → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun x => ∫ y in Ioc (a x) (b x), g x y) := by
  let D := {p : X × ℝ | p.2 ∈ Ioc (a p.1) (b p.1)}
  have hd : MeasurableSet D := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have he (x : X) : (∫ y in Ioc (a x) (b x), g x y) =
      ∫ y, D.indicator (Function.uncurry g) (x,y) := by
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  exact (hg.indicator hd).stronglyMeasurable.integral_prod_right'.measurable

theorem interval {g : X → ℝ → ℝ} {a b : X → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun x => ∫ y in a x..b x, g x y) :=
  (integral_Ioc ha hb hg).sub (integral_Ioc hb ha hg)

theorem row (S : Finset Sweep.Site → ℝ) (A : ℝ) {b t N : X → ℝ}
    (hb : Measurable b) (ht : Measurable t) (hN : Measurable N) :
    Measurable (fun x => Shift.row (fun n l => Pose.H S (b x) (b x*A) n (t x) l) A (N x)) := by
  apply interval (g := fun x l => l * (Pose.H S (b x) (b x*A) (N x+A/2) (t x) (l+A/2) -
    Pose.H S (b x) (b x*A) (N x) (t x) l)) measurable_const hN
  have hb' : Measurable (fun p : X × ℝ => b p.1) := hb.comp measurable_fst
  have ht' : Measurable (fun p : X × ℝ => t p.1) := ht.comp measurable_fst
  have hN' : Measurable (fun p : X × ℝ => N p.1) := hN.comp measurable_fst
  exact measurable_snd.mul ((pose S hb' (hb'.mul_const A) (hN'.add_const _) ht'
    (measurable_snd.add_const _)).sub (pose S hb' (hb'.mul_const A) hN' ht' measurable_snd))

theorem mean (S : Finset Sweep.Site → ℝ) (A : ℝ) {b t P : X → ℝ}
    (hb : Measurable b) (ht : Measurable t) (hP : Measurable P) :
    Measurable (fun x => Shift.mean (fun n l => Pose.H S (b x) (b x*A) n (t x) l) A (P x)) := by
  refine Measurable.div ?_ hP
  exact interval (g := fun x n => Shift.row (fun i l =>
    Pose.H S (b x) (b x*A) i (t x) l) A n) hP (hP.const_mul 2)
    (row S A (hb.comp measurable_fst) (ht.comp measurable_fst) measurable_snd)

theorem angular (S : Finset Sweep.Site → ℝ) (b A N : ℝ) :
    Measurable (fun t => ∫ l in Ioo 0 N, l *
      (Pose.H S b (b*A) N t l - Pose.H S b (4*A) N t l)) := by
  have hm (r : ℝ) : Measurable (fun p : ℝ × ℝ => Pose.H S b r N p.1 p.2) :=
    pose S measurable_const measurable_const measurable_const measurable_fst measurable_snd
  exact (measurable_snd.mul ((hm (b*A)).sub (hm (4*A)))).stronglyMeasurable.integral_prod_right.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Measure
end
