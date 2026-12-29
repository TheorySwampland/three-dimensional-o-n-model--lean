module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Order
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Annulus
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A uniform hard annulus bound on one normalized cluster. There is
no upper bound on either positive field or on the diameter of the
exterior support. Physical separation is fixed before the mesh limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Collision (Window State UnitFn)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {a b : RealTest} {D : ℝ}

private theorem sampled (d : Spacing) (x : Site) :
    ‖OrderedPhase.samplePoint (inverseMesh d) x‖ = d.val * ‖x‖ := by
  rw [samplePoint_inverseMesh]
  exact norm_sample_site d x

private theorem annulus_mesh (ha : Window a) (hb : Window b) (hD : 0 < D)
    (hi : ∀ x, D < ‖x‖ → a x = 0) (ho : ∀ x, ‖x‖ ≤ 8*D → b x = 0)
    (z : UnitFn) (d : Spacing) (hd : d.val ≤ D/2) (Λ : Finset Site) :
    Box.pair (Box.weights z d Λ (a+b)) (Box.weights z d Λ a) (Box.weights z d Λ b) ≤
      6 * Current.standardCurvature ⌈D/d.val⌉₊ := by
  let n := ⌈D/d.val⌉₊
  have he : D ≤ d.val*n := (div_le_iff₀' d.property).mp (Nat.le_ceil _)
  have hn : 2 ≤ n := by
    have h : (2:ℝ) ≤ n := (le_of_mul_le_mul_left
      (show d.val*2 ≤ d.val*n from (by linarith only [hd] : d.val*2 ≤ D).trans he) d.property)
    exact_mod_cast h
  have hu : d.val*n ≤ 2*D := by
    have hb' := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
      (div_nonneg hD.le d.property.le)) d.property
    rw [mul_add,mul_div_cancel₀ _ d.property.ne',mul_one] at hb'
    dsimp only [n]
    linarith only [hd,hD,hb']
  rw [Box.weights_add]
  have hc := Current.Twist.latticeCross_eq_mean Λ betaChi (Box.weights z d Λ a)
    (Box.weights z d Λ b)
  refine hc.symm.trans_le (Current.Twist.latticeCross_le n hn betaChi_pos.le le_rfl
    (Box.weights_nonneg z d Λ ha) (Box.weights_nonneg z d Λ hb) ?_ ?_)
  · intro x hx
    have hh : (n:ℝ) < ‖x.val‖ := lt_of_not_ge (fun h => hx (mem_box_norm.mpr h))
    have h : D < ‖OrderedPhase.samplePoint (inverseMesh d) x.val‖ :=
      (he.trans_lt (mul_lt_mul_of_pos_left hh d.property)).trans_eq (sampled d x.val).symm
    rw [Box.weights,hi _ h,mul_zero]
  · intro x hx
    have hh := mem_box_norm.mp hx
    push_cast at hh
    have h : ‖OrderedPhase.samplePoint (inverseMesh d) x.val‖ ≤ 8*D := by
      rw [sampled]
      exact (mul_le_mul_of_nonneg_left hh d.property.le).trans (by linarith only [hu])
    rw [Box.weights,ho _ h,mul_zero]

theorem hard_annulus :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
      IsFreeBoundaryState betaChi ν → IsRawField S → p ≠ 0 → Q ∈ clusterLaws ν S p →
      ∀ {a b : RealTest} {D : ℝ}, Window a → Window b → 0 < D →
      (∀ x, D < ‖x‖ → a x = 0) → (∀ x, ‖x‖ ≤ 8*D → b x = 0) →
      transverse (Rigid.normalizedLaw Q) (a+b) a b ≤ C := by
  obtain ⟨C,hC,h⟩ := Current.bounded_twist
  refine ⟨6*C,by positivity,?_⟩
  intro ν S p Q hν hS hp hQ a b D ha hb hD hi ho
  obtain ⟨z,d,hd,hl⟩ := realizing hν hS hp hQ
  have hr := fun n => FirstZero.law_regular hν hS z (d n)
  refine le_of_tendsto (transverse_mesh hl hr (sum_window ha hb) ha hb) ?_
  filter_upwards [hd.eventually_le_const (half_pos hD)] with n hn
  refine le_of_tendsto (Box.pair_limit hν hS z (d n) (sum_window ha hb) ha hb) ?_
  exact .of_forall fun Λ => (annulus_mesh ha hb hD hi ho z (d n) hn Λ).trans
    (mul_le_mul_of_nonneg_left (h _ (Nat.ceil_pos.mpr (div_pos hD (d n).property)))
      (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
