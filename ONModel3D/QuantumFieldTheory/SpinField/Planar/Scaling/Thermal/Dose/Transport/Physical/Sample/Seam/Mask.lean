module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Power
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Smoothly remove a transverse strip from the unit annulus.
The two retained tests have a gap at every stage. The residue is
dominated pointwise by the original test and vanishes off the seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open scoped ContDiff
open Real (smoothTransition)
open Sample.Tilt (Halves)

variable (g : Annulus 1)

def mask (f : QFTInfra.Foundation.Point 2 → ℝ) (hf : ContDiff ℝ ∞ f) : Annulus 1 :=
  ⟨(g.compact.smul_left (f := f)).toSchwartzMap (hf.smul (g.val.smooth ⊤)),fun x hx =>
    g.property x fun h => hx (by change f x • g.val x = 0; rw [h,smul_zero])⟩

theorem mask_apply (f : QFTInfra.Foundation.Point 2 → ℝ) (hf : ContDiff ℝ ∞ f) (x : QFTInfra.Foundation.Point 2) :
    (mask g f hf).val x = f x • g.val x := rfl

def rise (n : ℕ) (x : ℝ) := smoothTransition (((n:ℝ)+1)*x-1)
def keep (n : ℕ) (x : QFTInfra.Foundation.Point 2) := rise n (x 1)
def drop (n : ℕ) (x : QFTInfra.Foundation.Point 2) := rise n (-x 1)
def seam (n : ℕ) (x : QFTInfra.Foundation.Point 2) := 1 - keep n x - drop n x

private theorem rise_smooth (n : ℕ) : ContDiff ℝ ∞ (rise n) :=
  smoothTransition.contDiff.comp (show ContDiff ℝ ∞
    (fun x : ℝ => ((n:ℝ)+1)*x-1) by fun_prop)

theorem keep_smooth (n : ℕ) : ContDiff ℝ ∞ (keep n) :=
  (rise_smooth n).comp (show ContDiff ℝ ∞ (fun x : QFTInfra.Foundation.Point 2 => x 1) by fun_prop)

theorem drop_smooth (n : ℕ) : ContDiff ℝ ∞ (drop n) :=
  (rise_smooth n).comp (show ContDiff ℝ ∞ (fun x : QFTInfra.Foundation.Point 2 => -x 1) by fun_prop)

theorem seam_smooth (n : ℕ) : ContDiff ℝ ∞ (seam n) :=
  (contDiff_const.sub (keep_smooth n)).sub (drop_smooth n)

def right (n : ℕ) := mask g (keep n) (keep_smooth n)
def left (n : ℕ) := mask g (drop n) (drop_smooth n)
def rest (n : ℕ) := mask g (seam n) (seam_smooth n)

private theorem rise_zero {x : ℝ} {n : ℕ} (h : x ≤ ((n:ℝ)+1)⁻¹) : rise n x = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [← one_div,le_div_iff₀' (by positivity)] at h
  exact sub_nonpos.mpr h

private theorem rise_eventually {x : ℝ} (hx : 0 < x) : ∀ᶠ n in atTop, rise n x = 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [(ht.atTop_mul_const hx).eventually_ge_atTop 2] with n hn
  change 2 ≤ ((n:ℝ)+1)*x at hn
  apply smoothTransition.one_of_one_le
  linarith only [hn]

theorem gap (n : ℕ) : Halves ((n:ℝ)+1)⁻¹ (right g n) (left g n) := by
  constructor
  · intro x hx
    by_contra! h
    exact hx (by rw [right,mask_apply,keep,rise_zero h.le,zero_smul])
  intro x hx
  by_contra! h
  exact hx (by rw [left,mask_apply,drop,rise_zero (neg_le.mp h.le),zero_smul])

theorem thin : Thin g.val (fun n => (rest g n).val) := by
  have zero {x : ℝ} (hx : x ≤ 0) (n : ℕ) : rise n x = 0 :=
    rise_zero (hx.trans (by positivity))
  have bound (n : ℕ) (x : ℝ) : rise n x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  constructor
  · intro n x
    refine ⟨seam n x,?_,rfl⟩
    unfold seam keep drop
    rcases le_total (x 1) 0 with h|h
    · rw [zero h,sub_zero]
      exact ⟨sub_nonneg.mpr (bound n _).2,sub_le_self _ (bound n _).1⟩
    rw [zero (neg_nonpos.mpr h),sub_zero]
    exact ⟨sub_nonneg.mpr (bound n _).2,sub_le_self _ (bound n _).1⟩
  intro x hx
  rcases hx.lt_or_gt with h|h
  · filter_upwards [rise_eventually (neg_pos.mpr h)] with n hn
    rw [rest,mask_apply,seam,keep,drop,hn,zero h.le,sub_zero,sub_self,zero_smul]
  filter_upwards [rise_eventually h] with n hn
  rw [rest,mask_apply,seam,keep,drop,hn,zero (neg_nonpos.mpr h.le),sub_zero,sub_self,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
