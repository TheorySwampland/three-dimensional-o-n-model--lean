module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Positive

/-! Order of the longitudinal readings and of the transverse kernel.
The two comparisons have opposite directions. At zero source the
longitudinal reading vanishes, so the normalizing partition is at
least one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Real
open NonGaussian (betaChi)
open Collision (State UnitFn Window)
open scoped Topology

variable {Q : FieldLaw 2} {a b f g : RealTest} {t : ℝ}

theorem smul_window (ht : 0 ≤ t) (hf : Window f) : Window (t • f) :=
  ⟨hf.1.smul_left,fun x => mul_nonneg ht (hf.2 x)⟩

theorem diff_window (ha : Window a) (hb : Window b) (he : ∀ x, a x ≤ b x) :
    Window (b-a) :=
  ⟨hb.1.sub ha.1,fun x => sub_nonneg.mpr (he x)⟩

theorem transverse_smul (Q : FieldLaw 2) (a f g : RealTest) (t : ℝ) :
    transverse Q a f (t • g) = t * transverse Q a f g := by
  have he (ω : Field 2) : ω (componentTest 1 f) * ω (componentTest 1 (t • g)) *
      exp (field a ω) = t * (ω (componentTest 1 f) * ω (componentTest 1 g) * exp (field a ω)) := by
    unfold componentTest
    rw [map_smul,map_smul,smul_eq_mul,mul_left_comm _ t,mul_assoc]
  simp only [transverse,he,integral_const_mul,mul_div_assoc]

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)

include hν hS

theorem lattice_anti (z : UnitFn) (d : Spacing) (ha : Window a) (hb : Window b)
    (hf : Window f) (hg : Window g) : transverse (law ν S z d) (a+b) f g ≤
      transverse (law ν S z d) a f g := by
  refine le_of_tendsto_of_tendsto'
    (Box.pair_limit hν hS z d (sum_window ha hb) hf hg)
    (Box.pair_limit hν hS z d ha hf hg) fun Λ => ?_
  rw [Box.weights_add]
  exact Box.pair_anti (Box.weights_nonneg z d Λ ha)
    (le_add_of_nonneg_right (Box.weights_nonneg z d Λ hb))
    (Box.weights_nonneg z d Λ hf) (Box.weights_nonneg z d Λ hg)

variable (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
include hp hQ

theorem cluster_regular : FirstZero.RegularLaw (Rigid.normalizedLaw Q) := by
  obtain ⟨z,d,_,hl⟩ := realizing hν hS hp hQ
  exact FirstZero.RegularLaw.of_limit (fun n => FirstZero.law_regular hν hS z (d n)) hl

theorem cluster_anti (ha : Window a) (hb : Window b) (hf : Window f) (hg : Window g) :
    transverse (Rigid.normalizedLaw Q) (a+b) f g ≤ transverse (Rigid.normalizedLaw Q) a f g := by
  obtain ⟨z,d,_,hl⟩ := realizing hν hS hp hQ
  have hr := fun n => FirstZero.law_regular hν hS z (d n)
  exact le_of_tendsto_of_tendsto' (transverse_mesh hl hr (sum_window ha hb) hf hg)
    (transverse_mesh hl hr ha hf hg) fun n => lattice_anti hν hS z (d n) ha hb hf hg

theorem mean_zero (hf : Window f) : mean (Rigid.normalizedLaw Q) 0 f = 0 := by
  rw [cluster_ward hν hS hp hQ zero_window hf,transverse_zero]
  have h : componentTest (N := 2) 1 0 = 0 := by rw [componentTest,map_zero]
  simp only [h,map_zero,mul_zero,integral_zero]

theorem mean_mono (ha : Window a) (hb : Window b) (hf : Window f) (he : ∀ x, a x ≤ b x) :
    mean (Rigid.normalizedLaw Q) a f ≤ mean (Rigid.normalizedLaw Q) b f := by
  have h := (cluster_response hν hS hp hQ ha (diff_window ha hb he) hf).1
  rw [add_sub_cancel] at h
  exact sub_nonneg.mp h

theorem mean_nonneg (ha : Window a) (hf : Window f) :
    0 ≤ mean (Rigid.normalizedLaw Q) a f := by
  rw [← mean_zero hν hS hp hQ hf]
  exact mean_mono hν hS hp hQ zero_window ha hf ha.2

theorem partition_lower (ha : Window a) : 1 ≤ partition (Rigid.normalizedLaw Q) a := by
  let M := Rigid.normalizedLaw Q
  have hm := cluster_regular hν hS hp hQ
  have hz := mean_zero hν hS hp hQ ha
  simp only [mean,field_zero,exp_zero,mul_one,partition_zero,div_one] at hz
  have hi : Integrable (field a) M.toMeasure := by
    have he := Stress.Shear.Net.Law.integrable_power hm.products (componentTest 0 a) 1
    simp only [pow_one] at he
    exact he
  have hp' := (field_gaussian hm ha (le_max_left 0 _) (le_max_right _ _) 1).1
  simp only [one_mul] at hp'
  have hl := integral_mono (hi.add (integrable_const (1:ℝ))) hp' (fun ω => add_one_le_exp _)
  simp only [Pi.add_apply] at hl
  rw [integral_add hi (integrable_const _)] at hl
  simp [M,hz] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
