module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Unit

/-!
# The normalization of a box in physical units

The weights of a magnetic report are bounded by the inverse scale of the
box. For a box of a fixed physical size this is at most a constant times
the weight of one site of the sampled field.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Layer (mesh mesh_pos)
open Current.Lattice.Identify (unit_power)
open Stress.Fixed.Construction.Displacement
open Recovery.Smooth (unit_bounds)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ R : ℝ} {a : ℕ → Spacing}


/-- The inverse scale of a box of physical size at least R. -/
theorem scale_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ n : ℕ, R ≤ (a k).val * n →
      1 / Fold.scale ν (3 * n) ≤ B * mesh z (a k) := by
  let s : Spacing := ⟨R, hR⟩
  let b : ℕ → Spacing := fun k => ⟨(a k).val / R, div_pos (a k).property hR⟩
  have hb : Vanishing b := by
    change Tendsto (fun k => (a k).val / R) atTop (𝓝 0)
    simpa using Tendsto.div_const (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha) R
  have hab (k : ℕ) : (a k).val = s.val * (b k).val := (mul_div_cancel₀ _ hR.ne').symm
  have hu := unit_power hν hS h hb ha hab 1
  simp only [pow_one] at hu
  have hp : 0 < s.val ^ (-Δ) := Real.rpow_pos_of_pos hR (-Δ)
  obtain ⟨_, B, _, hB, hbound⟩ := unit_bounds hν hS h.convergence.1
    (Scaling.FirstZero.Ball.law_ne_zero h.nondegenerate)
  refine ⟨B * (2 / s.val ^ (-Δ)) * R⁻¹ ^ 3, by positivity, ?_⟩
  have hb₁ : ∀ᶠ k in atTop, (b k).val ≤ 1 :=
    (show Tendsto (fun k => (b k).val) atTop (𝓝 0) from hb).eventually_le_const zero_lt_one
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hb).eventually hbound, hb₁,
    hu.eventually_const_le (half_lt_self hp)] with k h₁ h₂ h₃ n hn
  have hb₀ : 0 < (b k).val := (b k).property
  have hz : 0 < (z (b k)).val := (z (b k)).property
  have hza : 0 < (z (a k)).val := (z (a k)).property
  have hr : meshRadius (b k) ≤ 3 * n := by
    rw [meshRadius_eq_floor h₂]
    have h₄ : (b k).val⁻¹ ≤ (n : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hb₀]
      change 1 ≤ (n : ℝ) * ((a k).val / R)
      rw [← mul_div_assoc, le_div_iff₀ hR, one_mul, mul_comm]
      exact hn
    have h₅ : ⌊(b k).val⁻¹⌋₊ ≤ n := Nat.floor_le_of_le h₄
    omega
  have hg := (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  have h₆ : 1 / Fold.scale ν (3 * n) ≤ Critical.amplitude ν (meshRadius (b k)) := by
    rw [one_div, Critical.amplitude]
    apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr (meshRadius_pos (b k))) _)
      (susceptibility_pos hg _)))
    exact Real.sqrt_le_sqrt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hr) 3) (susceptibility_mono hg (hr.trans (Nat.le_mul_of_pos_left _
      (by decide : 0 < 2)))) (susceptibility_pos hg _).le (by positivity))
  have h₇ : (z (b k)).val ≤ 2 / s.val ^ (-Δ) * (z (a k)).val := by
    rw [le_div_iff₀ hz] at h₃
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [h₃]
  refine h₆.trans (h₁.2.trans ?_)
  have h₈ : (b k).val = R⁻¹ * (a k).val := div_eq_inv_mul _ _
  calc
    _ ≤ B * (b k).val ^ 3 * (2 / s.val ^ (-Δ) * (z (a k)).val) := by gcongr
    _ = _ := by rw [h₈, mesh]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
