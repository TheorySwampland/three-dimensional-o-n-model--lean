module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Cancellation in one time coordinate of a product. The density
may have singularities, including on coincidence sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {m L : ℕ} {w : ℝ}

def errors (L : ℕ) (w a c : ℝ) (e : Fin 3) (n : ℕ) (x : Fin m → Fin 3 → ℝ) :=
  ∏ i, (1 - mask L w a c n (x i e))

theorem errors_bound (hl : 0 < L) (w a c : ℝ) (e : Fin 3) (n : ℕ)
    (x : Fin m → Fin 3 → ℝ) : |errors L w a c e n x| ≤ (1+(L:ℝ))^m := by
  rw [errors,Finset.abs_prod,← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => mask_le hl ..)

def slide (i : Fin m) (e : Fin 3) (L : ℕ) (w : ℝ) (k n : ℕ) :
    Fin m → Fin 3 → ℝ :=
  Pi.single i (Pi.single e ((k:ℝ)/speed L w n))

theorem slide_zero (i : Fin m) (e : Fin 3) (hl : 0 < L) (hw : 0 < w) (k : ℕ) :
    Tendsto (slide i e L w k) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun d => ?_
  by_cases hj : j = i
  · subst j
    by_cases hd : d = e
    · subst d
      simp only [slide,Pi.single_eq_same,Pi.zero_apply]
      exact tendsto_const_nhds.div_atTop (speed_top hl hw)
    simp only [slide,Pi.single_eq_same,Pi.single_eq_of_ne hd,Pi.zero_apply]
    exact tendsto_const_nhds
  simp only [slide,Pi.single_eq_of_ne hj,Pi.zero_apply]
  exact tendsto_const_nhds

theorem errors_cancel (i : Fin m) (e : Fin 3) (hl : 0 < L) (hw : 0 < w)
    (a c : ℝ) (x : Fin m → Fin 3 → ℝ) :
    ∀ᶠ n in atTop, ∑ k ∈ Finset.range L, errors L w a c e n (x + slide i e L w k n) = 0 := by
  filter_upwards [balanced hl hw a c (x i e)] with n hn
  let p := ∏ j ∈ Finset.univ.erase i, (1 - mask L w a c n (x j e))
  have he (k : ℕ) : errors L w a c e n (x + slide i e L w k n) =
      (1 - mask L w a c n (x i e + (k:ℝ)/speed L w n)) * p := by
    rw [errors,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
    · simp [slide]
    simp [slide,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [he]
  rw [← Finset.sum_mul,hn,zero_mul]

theorem integral_errors (hm : 0 < m) (hl : 0 < L) (hw : 0 < w)
    (a c : ℝ) (e : Fin 3) {F : (Fin m → Fin 3 → ℝ) → ℝ} (hi : Integrable F) :
    Tendsto (fun n => ∫ x, F x * errors L w a c e n x) atTop (𝓝 0) := by
  let i : Fin m := ⟨0,hm⟩
  apply cancel hi _ (errors_bound hl w a c e) hl (slide_zero i e hl hw)
    (errors_cancel i e hl hw a c)
  intro n
  unfold errors
  exact continuous_finsetProd _ fun j _ => continuous_const.sub
    ((smooth_mask L w a c n).continuous.comp ((continuous_apply e).comp (continuous_apply j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
