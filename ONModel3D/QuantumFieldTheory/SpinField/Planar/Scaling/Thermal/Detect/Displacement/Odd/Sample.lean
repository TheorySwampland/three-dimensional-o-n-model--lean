module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid

/-! Separated copies of one test in a larger free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

variable {d : ℕ} {C : ℝ} {u v : Site}

theorem single [Coupling β] (hC : 0 < C) (hc : Price β r C) (hr : 0 < r)
    (hX : Test r X P) (hu : u ∈ box d) :
    (∫ σ, sample r X u σ ∂(freeCube β (2*(width d*r))).toMeasure) ≤ C * moment β r X := by
  have hx : Apart (fun _ : Fin 1 => cell r u) (2*r) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have h := product_le hC hc hr (width_ge d) (fun _ => cell_mem r hu) hx
    (bounded_pow hX.bounded 6) hX.six_support
  simp only [Fin.prod_univ_one, pow_one, shift, Function.comp_apply, abs_pow, abs_abs] at h
  exact h

theorem double [Coupling β] (hC : 0 < C) (hc : Price β r C) (hr : 0 < r)
    (hX : Test r X P) (hu : u ∈ box d) (hv : v ∈ box d) (huv : u ≠ v) :
    (∫ σ, sample r X u σ * sample r X v σ ∂(freeCube β (2*(width d*r))).toMeasure) ≤
      C^2 * moment β r X ^ 2 := by
  let x : Fin 2 → Site := ![cell r u, cell r v]
  have hx : Apart x (2*r) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact cell_separated hr huv
    · exact cell_separated hr (Ne.symm huv)
    · exact (hij rfl).elim
  have hy (i : Fin 2) : x i ∈ box (width d * r) := by
    fin_cases i
    · exact cell_mem r hu
    · exact cell_mem r hv
  have h := product_le hC hc hr (width_ge d) hy hx
    (bounded_pow hX.bounded 6) hX.six_support
  simp only [Fin.prod_univ_two, shift, Function.comp_apply, abs_pow, abs_abs] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
