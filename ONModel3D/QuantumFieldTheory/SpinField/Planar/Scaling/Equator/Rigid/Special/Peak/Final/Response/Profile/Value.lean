module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise and local Hölder costs on the support of the physical gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}


structure Local (w : Window) (W : Point 2 → ℝ) (K : ℝ) (f : Point 2 → ℝ) : Prop where
  positive : 0 ≤ K
  value : ∀ y, ‖y‖ ≤ 4*w.f → |f y| ≤ K*W y
  change : ∀ y z, ‖y‖ ≤ 4*w.f → ‖z‖ ≤ 4*w.f → dist z y ≤ 1 →
    |f z - f y| ≤ (K*W y)*dist z y^(1/8:ℝ)

namespace Local

theorem mono (h : Local w W K f) (hW : 0 ≤ W) (hc : K ≤ C) : Local w W C f :=
  ⟨h.positive.trans hc,fun y hy => (h.value y hy).trans (mul_le_mul_of_nonneg_right hc (hW y)),
   fun y z hy hz hd => (h.change y z hy hz hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hW y))
      (rpow_nonneg dist_nonneg _))⟩

theorem product (hf : Local w (fun _ => 1) K f) (hg : Local w W D g) :
    Local w W (2*K*D) (fun y => f y * g y) := by
  have hk := hf.positive
  have hd := hg.positive
  refine ⟨by positivity,fun y hy => ?_,fun y z hy hz he => ?_⟩
  · rw [abs_mul]
    have hu := hf.value y hy
    rw [mul_one] at hu
    refine (mul_le_mul hu (hg.value y hy) (abs_nonneg _) hk).trans ?_
    rw [← mul_assoc,show 2*K*D*W y = 2*(K*D*W y) by ring]
    exact le_mul_of_one_le_left (by
      rw [mul_assoc]
      exact mul_nonneg hk ((abs_nonneg _).trans (hg.value y hy))) one_le_two
  exact (Optics.product (hf.value z hz) (hg.value y hy) (hg.change y z hy hz he)
    (hf.change y z hy hz he)).trans_eq (by ring)

theorem finite_product {ι : Type} (s : Finset ι) (v : ι → Point 2 → ℝ)
    (h : ∀ i, Local w (fun _ => 1) K (v i)) :
    Local w (fun _ => 1) ((2*K)^s.card) (fun y => ∏ i ∈ s, v i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero]
    exact ⟨zero_le_one,fun _ _ => by simp,fun y z _ _ _ => by
      simp only [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (rpow_nonneg dist_nonneg _)⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact (h i).product ih

theorem finite_sum {ι : Type} [Fintype ι] (v : ι → Point 2 → ℝ)
    (hn : 0 ≤ K) (h : ∀ i, Local w W K (v i)) :
    Local w W (Fintype.card ι*K) (fun y => ∑ i, v i y) := by
  refine ⟨by positivity,fun y hy => ?_,fun y z hy hz hd => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h i).value y hy)).trans_eq
        (by rw [nsmul_eq_mul,Finset.card_univ,mul_assoc]))
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h i).change y z hy hz hd)).trans_eq
      (by rw [nsmul_eq_mul,Finset.card_univ]; ring))

end Local
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
