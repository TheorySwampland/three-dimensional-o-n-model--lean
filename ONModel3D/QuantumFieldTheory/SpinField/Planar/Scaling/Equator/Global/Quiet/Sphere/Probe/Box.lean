module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Finite
import Mathlib.Tactic.Ring

/-! The effect of adding a nonnegative source in a finite free box
is bounded by the two transverse insertions in the *new* field.
This keeps the strength of every occupied intermediate shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Box

open StatisticalMechanics LeeYang Stiffness
open OrderedPhase.Radial
open Current.Twist (action graph transverse continuous_action transverse_nonneg)

variable {Λ : Finset Site} {a b f : ↥Λ → ℝ}

def axial (a f : ↥Λ → ℝ) : ℝ := mean (action Λ a) (projection f 0)

def pair (a f b : ↥Λ → ℝ) : ℝ :=
  mean (action Λ a) fun σ => projection f 1 σ * projection b 1 σ

theorem pair_eq (a f b : ↥Λ → ℝ) :
    pair a f b = ∑ i, ∑ j, f i * b j * transverse Λ a i j := by
  have hm := Slab.mean_double (continuous_action a)
    (F := fun x y σ => (σ x).val 1 * (σ y).val 1)
    (fun x y => (ExternalField.Decay.continuous_coord x 1).mul
      (ExternalField.Decay.continuous_coord y 1)) (fun x y => f x * b y)
  refine Eq.trans (congrArg (mean (action Λ a)) ?_) hm
  funext σ
  rw [projection,projection,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem axial_eq (a f : ↥Λ → ℝ) :
    axial a f = ∑ i, f i * mean (action Λ a) (fun σ => (σ i).val 0) := by
  have hm := ExternalField.Decay.mean_combine (continuous_action a) f (fun _ => 0)
    (fun i σ => (σ i).val 0) (fun i σ => (σ i).val 0)
    (fun i => ExternalField.Decay.continuous_coord i 0)
    (fun i => ExternalField.Decay.continuous_coord i 0)
  simp only [zero_mul,add_zero] at hm
  exact hm

theorem ward (a f : ↥Λ → ℝ) : axial a f = pair a f a := by
  rw [axial_eq,pair_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [action,Slab.kernel_ward (j := 1) (by decide),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm

theorem axial_mono (ha : 0 ≤ a) (hb : a ≤ b) (hf : 0 ≤ f) :
    axial a f ≤ axial b f := by
  rw [axial_eq,axial_eq]
  obtain ⟨_,_,_,⟨D⟩⟩ := Slab.exists_separating (N := 2) (i := 0) (j := 1)
    (by decide) (by decide) (by decide)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hf i)
  refine Slab.mean_mono (ExternalField.Decay.continuous_coord i 0)
    (fun h hh j => Slab.covariance_nonneg (Slab.continuous_act ..) ?_) ha hb
  exact (Slab.density_act D (graph Λ).nonneg hh).spin i j

theorem pair_anti {d : ↥Λ → ℝ} (ha : 0 ≤ a) (hd : a ≤ d) (hf : 0 ≤ f) (hb : 0 ≤ b) :
    pair d f b ≤ pair a f b := by
  rw [pair_eq,pair_eq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf i) (hb j))
  exact Slab.kernel_anti (by decide) (by decide) (by decide) (graph Λ).nonneg ha hd i j

theorem response (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    0 ≤ axial (a+b) f - axial a f ∧
    axial (a+b) f - axial a f ≤ pair (a+b) f b ∧
    pair (a+b) f b ≤ pair 0 f b := by
  refine ⟨sub_nonneg.mpr (axial_mono ha (le_add_of_nonneg_right hb) hf),?_,
    pair_anti le_rfl (add_nonneg ha hb) hf hb⟩
  rw [ward,ward]
  have he : pair (a+b) f (a+b) = pair (a+b) f a + pair (a+b) f b := by
    simp only [pair_eq,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  rw [he,add_comm,sub_le_iff_le_add]
  exact add_le_add_right (pair_anti ha (le_add_of_nonneg_right hb) hf ha) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Box
end
