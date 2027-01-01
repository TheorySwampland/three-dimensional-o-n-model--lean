module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Cut


/-! Pair a true positive-order series with the first-degree scalar direction given by its evaluation on the physical curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

def curve (n : ℕ) (f : Direction) (t : ℝ) :=
  ∑ k ∈ range n, t^(k+1) * coeff (k+1) f

def ray (r : ℝ) : Direction := C r * X

theorem ray_coeff (r : ℝ) (i : ℕ) :
    coeff i (ray r) = if i = 1 then r else 0 := by
  simpa only [ray,pow_one] using coeff_C_mul_X_pow r 1 i

theorem ray_zero (r : ℝ) : constantCoeff (ray r) = 0 := by simp [ray]

theorem curve_link {f : Direction} (hf : constantCoeff f = 0) (n : ℕ) :
    linked n (f,fun t => ray (curve n f t)) := by
  let y : Pair := ∑ k ∈ range n, coeff (k+1) f • basis (k+1) 1
  have hy : y ∈ span n := by
    refine (span n).sum_mem fun k hk => (span n).smul_mem _ (generator (by omega) ?_)
    rw [mul_one]
    exact mem_range.mp hk
  refine ⟨y,hy,fun i hi => ⟨?_,fun t => ?_⟩⟩
  · change coeff i f = coeff i y.1
    simp only [y,Prod.fst_sum,Prod.smul_fst,basis,map_sum,map_smul,smul_eq_mul,coeff_X_pow]
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,hf]
    | succ i =>
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),ite_eq_left rfl,mul_one]
      intro j _ hj
      rw [ite_eq_right (by omega),mul_zero]
  change coeff i (ray (curve n f t)) = coeff i (y.2 t)
  simp only [ray_coeff,y,Prod.snd_sum,Prod.smul_snd,basis,Finset.sum_apply,Pi.smul_apply,
    map_sum,map_smul,smul_eq_mul,mono,coeff_C_mul_X_pow]
  by_cases he : i = 1
  · simp only [ite_eq_left he,curve]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
