module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Annulus
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product

/-! Additivity of the compact transverse legs and the order of a
terminal field. Enlarging the terminal field is allowed even when a
separate nonnegative background is already present. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Filter Real
open NonGaussian (betaChi)
open Collision (Window State)

variable {Q : FieldLaw 2} {a b f g : RealTest}

theorem transverse_comm (Q : FieldLaw 2) (a f g : RealTest) :
    transverse Q a f g = transverse Q a g f := by
  unfold transverse
  congr 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [mul_comm (ω (componentTest 1 f))]

private theorem transverse_integrable (hr : FirstZero.RegularLaw Q) (ha : Window a)
    (f g : RealTest) :
    Integrable (fun ω => ω (componentTest 1 f) * ω (componentTest 1 g) * exp (field a ω))
      Q.toMeasure := by
  have hm : MemLp (fun ω => ω (componentTest 1 f) * ω (componentTest 1 g)) 2 Q.toMeasure := by
    have hi := Stress.Shear.Net.Law.memLp_product hr.products ![componentTest 1 f,componentTest 1 g]
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hi
    exact hi
  suffices MemLp (fun ω => exp (field a ω)) 2 Q.toMeasure from hm.integrable_mul this
  rw [memLp_two_iff_integrable_sq (continuous_field a).rexp.aestronglyMeasurable]
  have he := (field_gaussian hr ha (le_max_left 0 _) (le_max_right _ _) 2).1
  simp only [sq,two_mul,exp_add] at he ⊢
  exact he

theorem transverse_add (hr : FirstZero.RegularLaw Q) (ha : Window a) (f g b : RealTest) :
    transverse Q a f (g+b) = transverse Q a f g + transverse Q a f b := by
  have he : componentTest (N:=2) 1 (g+b) = componentTest 1 g + componentTest 1 b := by
    unfold componentTest
    rw [map_add]
  simp only [transverse,he,map_add,mul_add,add_mul]
  rw [integral_add (transverse_integrable hr ha f g) (transverse_integrable hr ha f b),add_div]

theorem transverse_sum {ι : Type*} (hr : FirstZero.RegularLaw Q) (ha : Window a)
    (f : ι → RealTest) (s : Finset ι) (g : RealTest) :
    transverse Q a (∑ i ∈ s, f i) g = ∑ i ∈ s, transverse Q a (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : componentTest (N:=2) 1 0 = 0 := by rw [componentTest,map_zero]
    simp [transverse,he]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,transverse_comm,transverse_add hr ha,
      transverse_comm Q a g (f i),transverse_comm Q a g _,ih]

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem arrival (ha : Window a) (hb : Window b) (hf : Window f) :
    let M := Rigid.normalizedLaw Q
    transverse M (a+b) f b = mean M (a+b) f - transverse M (a+b) f a := by
  have hr := cluster_regular hν hS hp hQ
  dsimp only
  rw [cluster_ward hν hS hp hQ (sum_window ha hb) hf,
    transverse_add hr (sum_window ha hb),add_sub_cancel_left]

theorem arrival_mono (ha : Window a) (hb : Window b) (hf : Window f) (hg : Window g)
    (he : ∀ x, b x ≤ g x) :
    let M := Rigid.normalizedLaw Q
    transverse M (a+b) f b ≤ transverse M (a+g) f g := by
  dsimp only
  rw [arrival hν hS hp hQ ha hb hf,arrival hν hS hp hQ ha hg hf]
  refine sub_le_sub (mean_mono hν hS hp hQ (sum_window ha hb) (sum_window ha hg)
    hf (fun x => add_le_add_right (he x) _)) ?_
  have h := cluster_anti hν hS hp hQ (sum_window ha hb) (diff_window hb hg he) hf ha
  rw [add_assoc,add_sub_cancel] at h
  exact h

theorem arrival_compare {d e : RealTest}
    (ha : Window a) (hb : Window b) (hf : Window f) (hd : Window d) (he : Window e)
    (hda : ∀ x, d x ≤ a x) (hbe : ∀ x, b x ≤ e x) :
    let M := Rigid.normalizedLaw Q
    transverse M (a+b) f b ≤ transverse M (d+e) f e := by
  refine le_trans ?_ (arrival_mono hν hS hp hQ hd hb hf he hbe)
  have h := cluster_anti hν hS hp hQ (sum_window hd hb) (diff_window hd ha hda) hf hb
  rw [add_right_comm,add_sub_cancel] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
