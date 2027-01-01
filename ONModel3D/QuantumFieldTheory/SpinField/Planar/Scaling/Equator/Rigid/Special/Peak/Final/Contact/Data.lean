module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Data for one centre and the unshifted source.
The positive perturbation step controls the field at zero as
well as its expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Contact

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero smooth_deriv)
variable {c d : Point 2} {B C D A H J K R E M U V h : ℝ}

open Single (Panel Base Step)
open Source.Expansion (Schedule affine)

variable {n m k : ℕ} {s₀ : Schedule F.ν B}
    {a q l N P Z Y z r : ℝ} {f g : Point 2 → ℝ}

theorem step_field (h : Step f g r) (x : Point 2) : |f x-g x| ≤ r := by
  obtain ⟨t,ht,u,v,hu,hv,h⟩ := h
  have he := congrFun h x
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at he
  have h₁ := mul_le_of_le_one_right ht.1 (hu.source.range x).2
  have h₂ := mul_le_of_le_one_right ht.1 (hv.source.range x).2
  have h₃ := mul_nonneg ht.1 (hu.source.range x).1
  have h₄ := mul_nonneg ht.1 (hv.source.range x).1
  exact abs_le.mpr ⟨by linarith only [he,h₁,h₄,ht.2],by linarith only [he,h₂,h₃,ht.2]⟩

def distance (c : Point 2) := ‖c‖^(1/2:ℝ)

variable (p : Panel F w s₀ n m k a q l C J E K D N P H V U A)
structure Facts (F : Frame) (w : Window) (t s : ℝ) (c : Point 2)
    {B : ℝ} (s₀ : Schedule F.ν B) (V U : ℝ) : Prop where
  left : Base s₀ (Single.field F w t s c)
  right : Base s₀ (Single.field F w t s 0)
  first : |Single.length t s c 0| ≤ V
  last : |Single.length t s 0 0| ≤ V
  common : Step (Single.field F w t s c) (Single.field F w t s 0) (U*distance c)
  radius : |Single.length t s c 0-Single.length t s 0 0| ≤ U*distance c

include p in
theorem facts (h : Single.Data F w s Y R (B-1) V U) (ht : t ∈ Icc (0:ℝ) Y)
    (hc : ‖c‖ ≤ R) : Facts F w t s c s₀ V U := by
  have hz : ‖(0:Point 2)‖ ≤ R := by rw [norm_zero]; exact (norm_nonneg _).trans hc
  have h₁ := h.local_bound t ht c hc
  have h₂ := h.local_bound t ht 0 hz
  have h₃ := h.change t ht c hc t ht 0 hz
  simp only [sub_self,abs_zero,zero_add,sub_zero] at h₃
  exact ⟨p.local_source h₁.1 h₁.2.1,p.local_source h₂.1 h₂.2.1,h₁.2.2.1,h₂.2.2.1,h₃.1,h₃.2⟩

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
