module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Left

/-! Identify the reference kernel on a true spin observation. In
particular it is independent of which finite exterior was recorded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open MeasureTheory Matrix Filter
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell cells measurable_cell)

variable {X U Y : Type} [Fintype X] [Fintype U] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass U] [MeasurableSingletonClass Y]
    (μ : Measure Config) [IsFiniteMeasure μ] {q : Config → X × U} {g : Config → Y}

def joint (q : Config → X × U) (g : Config → Y) : Matrix (X × U) Y ℝ :=
  .of fun w y => μ.real (cell q w ∩ cell g y)

def kernel (q : Config → X × U) (u : U) (x : X) :=
  μ.real (cell q (x,u)) / μ.real (cell (Prod.snd ∘ q) u)

omit [Fintype X] [Fintype U] [MeasurableSingletonClass X] [MeasurableSingletonClass U]
  [MeasurableSpace X] [MeasurableSpace U] in
theorem row_joint (q : Config → X × U) (hg : Measurable g) (w : X × U) :
    row (joint μ q g) w = μ.real (cell q w) := by
  have h := cells (μ := μ.restrict (cell q w)) hg (integrable_const (1:ℝ))
  simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply (measurable_cell hg _),
    Set.inter_comm _ (cell q w),row,joint,Matrix.of_apply] using h.symm

omit [Fintype U] [MeasurableSingletonClass U] in
theorem weight_joint (hq : Measurable q) (hg : Measurable g) (u : U) :
    weight (joint μ q g) u = μ.real (cell (Prod.snd ∘ q) u) := by
  have h := cells (μ := μ.restrict (cell (Prod.snd ∘ q) u)) hq.fst (integrable_const (1:ℝ))
  have he (x : X) : cell (fun a => (q a).1) x ∩ cell (Prod.snd ∘ q) u = cell q (x,u) := by
    ext a
    simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply, Prod.ext_iff]
  simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply (measurable_cell hq.fst _),
    he] at h
  simp_rw [weight,row_joint μ q hg]
  exact h.symm

omit [Fintype U] [MeasurableSingletonClass U] in
theorem kernel_eq (hq : Measurable q) (hg : Measurable g) :
    conditional (joint μ q g) = kernel μ q := by
  funext u x
  rw [conditional,row_joint μ q hg,weight_joint μ hq hg,kernel]

variable (ν : ProbabilityMeasure Config)

theorem total_joint (hq : Measurable q) (hg : Measurable g) :
    (∑ x, ∑ y, joint ν.toMeasure q g x y) = 1 := by
  rw [← sum_weight]
  simp_rw [weight_joint ν.toMeasure hq hg]
  have h := cells (μ := ν.toMeasure) (measurable_snd.comp hq) (integrable_const (1 : ℝ))
  simpa only [setIntegral_const,smul_eq_mul,mul_one,integral_const,probReal_univ,one_smul,
    measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] using h.symm

theorem observed [DecidableEq U] {I : Type} [Fintype I] [DecidableEq I]
    (hq : Measurable q) (hg : Measurable g) (a : X × U → I) {r : ℝ} (hr : 0 < r) :
    let p := joint ν.toMeasure q g
    (∑ u, ∑ y, ∑ x, (Real.sqrt (p (x,u) y) -
      (clamp (kernel ν.toMeasure q u) (fun v => a (v,u)) r *ᵥ
        (fun v => Real.sqrt (p (v,u) y))) x)^2) ≤
      Entry.left ν.toMeasure q g (Label.tag a) + r * Fintype.card I := by
  have h := vacuum (p := joint ν.toMeasure q g) (fun _ _ => measureReal_nonneg)
    (total_joint ν hq hg) a hr
  rw [← kernel_eq ν.toMeasure hq hg]
  rw [Entry.left_joint q hg _ (p := fun w => joint ν.toMeasure q g w.1 w.2) (fun _ _ => rfl)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
