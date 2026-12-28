module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-!
# Magnetic domination after an exterior cut

Every word in the square has finite support, so it eventually lies in
the punctured free volume. The exterior comparison is uniform in the
number of legs and the signed coefficients of the polynomial.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

theorem integral_abs_sq_le (ν : ProbabilityMeasure (SpinConfiguration 2))
    {H : Observable} (h : Continuous H) :
    (∫ σ, |H σ| ∂ν.toMeasure)^2 ≤ ∫ σ, H σ ^ 2 ∂ν.toMeasure := by
  have hi := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (f := fun σ => |H σ|) (g := fun _ => (1 : ℝ)) (ρ := ν.toMeasure)
    ((h.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)
  have hpos : 0 ≤ ∫ σ, H σ ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
  simpa only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul,
    Real.sqrt_one, Real.sq_sqrt hpos] using pow_le_pow_left₀ (abs_nonneg _) hi 2

namespace ContactGrid

variable {ν out : ProbabilityMeasure (SpinConfiguration 2)}
    {n r : ℕ} {x : Site} {φ : ℕ → ℕ}

theorem spinKernel_outside_le (hν : IsFreeBoundaryState betaChi ν)
    (hφ : StrictMono φ)
    (ho : Tendsto (fun j => volumeLaw betaChi (move x (box (φ j) \ box (4*r))) 0
      (exterior 0)) atTop (𝓝 out)) {y : Fin n → Site}
    (hy : ∀ i, y i - x ∉ box (8*r))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) :
    |spinKernel out z b l y| ≤ spinKernel ν z b (fun _ => 0) y := by
  refine spinKernel_volume_limit_le hν ho ?_ z b l
  refine eventually_all.mpr fun i => ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_subset_box {y i - x})] with j hj
  have hh : y i - x ∈ box (φ j) \ box (4*r) :=
    Finset.mem_sdiff.mpr ⟨hj (Finset.mem_singleton_self _),
      fun h => hy i (Cut.box_subset (by omega) h)⟩
  simpa using (mem_move x _).mpr hh

theorem polynomial_outside_le (hν : IsFreeBoundaryState betaChi ν)
    (hφ : StrictMono φ)
    (ho : Tendsto (fun j => volumeLaw betaChi (move x (box (φ j) \ box (4*r))) 0
      (exterior 0)) atTop (𝓝 out)) {Y : Finset (Fin n → Site)} {q : (Fin n → Site) → ℝ}
    (hy : ∀ y ∈ Y, q y ≠ 0 → ∀ i, y i - x ∉ box (8*r))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) :
    (∫ σ, |polynomial z b l Y q σ| ∂out.toMeasure)^2 ≤
      ∫ σ, (polynomial z b (fun _ => 0) Y (fun y => |q y|) σ)^2 ∂ν.toMeasure := by
  refine (integral_abs_sq_le out (polynomial_continuous z b l Y q)).trans ?_
  rw [polynomial_square, polynomial_square]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  by_cases ha : q u = 0
  · simp [ha]
  by_cases hb : q v = 0
  · simp [hb]
  have hu' := hy u hu ha
  have hv' := hy v hv hb
  have huv : ∀ i, Fin.append u v i - x ∉ box (8*r) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hu' j
    · rw [Fin.append_right]
      exact hv' j
  have he : Fin.append (fun _ : Fin n => (0 : Fin 2)) (fun _ : Fin n => 0) = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, he]
  exact mul_le_mul_of_nonneg_left (spinKernel_outside_le hν hφ ho huv z b _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
