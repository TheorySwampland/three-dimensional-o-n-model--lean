module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Integrate the translated cell values. The same volume bound applies
to the prediction seminorm and to the free second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open QFTInfra.LatticeMaximalCorrelation (shift shift_add shift_sub)
open Selection.Network.Eliminate.Origin.Cap.Law (root_count)

variable {ν : Grid.Law} {n r s : ℕ} {F G : Site → Observable} {D : ℝ}

def assemble (n : ℕ) (F : Site → Observable) : Observable :=
  (mesh n).val^3 • ∑ x ∈ box (3*n), shift x (F x)

theorem assemble_add (F G : Site → Observable) (n : ℕ) :
    assemble n (F + G) = assemble n F + assemble n G := by
  simp only [assemble,Pi.add_apply,shift_add,Finset.sum_add_distrib,smul_add]

theorem assemble_sub (F G : Site → Observable) (n : ℕ) :
    assemble n (F - G) = assemble n F - assemble n G := by
  simp only [assemble,Pi.sub_apply,shift_sub,Finset.sum_sub_distrib,smul_sub]

theorem assemble_bounded (hb : ∀ x, IsBoundedObservable (F x)) (n : ℕ) :
    IsBoundedObservable (assemble n F) :=
  (IsBoundedObservable.finsetSum (fun x => shift x (F x))
    (fun x => (hb x).translate x) _).smul _

theorem assemble_support (hf : ∀ x, DependsOn (F x) (box s : Set Site)) (hr : s + 3*n ≤ r) :
    DependsOn (assemble n F) (box r : Set Site) := by
  intro σ τ h
  simp only [assemble,Pi.smul_apply,Finset.sum_apply]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun x hx => hf x fun y hy => h (x+y) ?_)
  exact mem_box_norm.mpr ((norm_add_le x y).trans ((add_le_add
    (mem_box_norm.mp hx) (mem_box_norm.mp hy)).trans (by exact_mod_cast
      (show 3*n+s ≤ r by omega))))

theorem sum_price (hn : 0 < n) (hD : 0 ≤ D) {f : Site → ℝ}
    (hf : ∀ x ∈ box (3*n), f x ≤ D) :
    (mesh n).val^3 * ∑ x ∈ box (3*n), f x ≤ 729 * D := by
  have hd : ((3*n:ℕ):ℝ)/n ≤ 3 := by push_cast; field_simp; exact le_rfl
  have hc := root_count hn (by omega : 0 < 3*n) hd (Finset.Subset.refl _)
  norm_num at hc
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf)
    (pow_nonneg (mesh n).property.le 3)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hD

theorem assemble_price (hn : 0 < n) (hD : 0 ≤ D) (hb : ∀ x, IsBoundedObservable (F x))
    (hf : ∀ x ∈ box (3*n), prediction (shift x (F x)) r ≤ D) :
    prediction (assemble n F) r ≤ 729 * D := by
  rw [assemble,prediction_smul,abs_of_pos (pow_pos (mesh n).property 3)]
  exact (mul_le_mul_of_nonneg_left
    (prediction_finsetSum_le r (fun x => shift x (F x)) (fun x => (hb x).translate x) _)
    (pow_nonneg (mesh n).property.le 3)).trans (sum_price hn hD hf)

theorem assemble_moment (hn : 0 < n) (hD : 0 ≤ D)
    (hf : ∀ x ∈ box (3*n), MemLp (shift x (F x)) 2 ν.toMeasure ∧
      lpNorm (shift x (F x)) 2 ν.toMeasure ≤ D) :
    MemLp (assemble n F) 2 ν.toMeasure ∧
    Real.sqrt (∫ σ, assemble n F σ ^ 2 ∂ν.toMeasure) ≤ 729 * D := by
  have hi : MemLp (assemble n F) 2 ν.toMeasure :=
    (memLp_finsetSum' _ fun x hx => (hf x hx).1).const_smul _
  refine ⟨hi,?_⟩
  have he : lpNorm (assemble n F) 2 ν.toMeasure =
      Real.sqrt (∫ σ, assemble n F σ ^ 2 ∂ν.toMeasure) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hi.aestronglyMeasurable,Real.sqrt_eq_rpow]
    norm_num [Real.norm_eq_abs]
  rw [← he,assemble,lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_of_nonneg (pow_nonneg (mesh n).property.le 3)]
  exact (mul_le_mul_of_nonneg_left
    (lpNorm_sum_le (fun x hx => (hf x hx).1) (by norm_num))
    (pow_nonneg (mesh n).property.le 3)).trans (sum_price hn hD fun x hx => (hf x hx).2)

theorem assemble_integral (hb : ∀ x, IsBoundedObservable (F x)) {X : Observable}
    (hx : IsBoundedObservable X) (ν : Grid.Law) (n : ℕ) :
    (∫ σ, assemble n F σ * X σ ∂ν.toMeasure) = (mesh n).val^3 * ∑ x ∈ box (3*n),
      ∫ σ, shift x (F x) σ * X σ ∂ν.toMeasure := by
  simp only [assemble,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum]
  exact fun x _ => (((hb x).translate x).mul hx).integrable ν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
end
