module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Pair

/-!
# The strength of the pair in physical units

The two-point function at the length of the pair fixes the power of the
physical length. The limiting coefficient is the one used in the
splitting of the magnetic kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {w : ℝ}

theorem position_along (b : Spacing) (i : Fin 3) (q : ℕ) :
    position b (along i q) = (b.val * (q : ℝ)) • axis (d := 2) i := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [position, along, axis]
  · simp [position, along, axis, h]

theorem radius_axis (i : Fin 3) : radius (axis i : Point 2) = 1 := by
  fin_cases i <;> simp [radius, axis, Fin.sum_univ_three]

theorem twoPoint_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hw : 0 < w)
    (hp : Tendsto (fun k => (a k).val * ((2 * p k : ℕ) : ℝ)) atTop (𝓝 w)) (i : Fin 3) :
    Tendsto (fun k => (z (a k)).val ^ 2 * twoPoint ν (along i (2 * p k))) atTop
      (𝓝 (2 * w ^ (-2 * Δ))) := by
  let v : Point 2 := w • axis (d := 2) i
  have hr : radius v = w := by
    rw [Geometry.radius_smul hw.le, radius_axis, mul_one]
  have hv : v ≠ 0 := by
    intro he
    rw [he] at hr
    simp [radius] at hr
    exact hw.ne hr
  have hi : Function.Injective ![(0 : Point 2), v] := by
    intro j l hjl
    fin_cases j <;> fin_cases l <;> simp_all [eq_comm]
  have hx : Tendsto (fun k => position (a k) ∘ ![(0 : Site), along i (2 * p k)]) atTop
      (𝓝 ![0, v]) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · refine tendsto_const_nhds.congr fun k => ?_
      funext m
      simp [position]
    · refine (hp.smul_const (axis (d := 2) i)).congr fun k => ?_
      exact (position_along _ _ _).symm
  have hl (c : Fin 2) := spinKernelLimit_of_conformal hν hS h 2 ![c, c] _ hi _ ha _ hx
  have hk (c : Fin 2) : K 2 ![c, c] ![0, v] = w ^ (-2 * Δ) := by
    refine (h.normalization c c 0 v hv.symm).trans ((ite_eq_left rfl).trans ?_)
    change radius (0 - v) ^ (-2 * Δ) = _
    rw [zero_sub, Geometry.radius_neg, hr]
  have hs := (hl 0).add (hl 1)
  have he := (congrArg₂ (· + ·) (hk 0) (hk 1)).trans (two_mul _).symm
  refine (hs.mono_right (le_of_eq (congrArg 𝓝 he))).congr fun k => ?_
  rw [PointSplitting.twoPoint_sum, mul_add]
  rfl

/-- The coefficient of the determinant after both magnetic units have
been removed. The half-width is one half of the physical length. -/
theorem strength_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (hw : 0 < w)
    (hp : Tendsto (fun k => (a k).val * ((2 * p k : ℕ) : ℝ)) atTop (𝓝 w)) (B : ℝ) (i : Fin 3) :
    Tendsto (fun k => (a k).val⁻¹ ^ 2 * strength ν B i (p k) / (z (a k)).val ^ 2) atTop
      (𝓝 (w ^ (2 * Δ - 2) / (8 * Real.pi * B))) := by
  have ht := twoPoint_limit hν hS h ha hw hp i
  have hpow : 0 < w ^ (-2 * Δ) := Real.rpow_pos_of_pos hw _
  have hl := (tendsto_const_nhds (x := (4 * Real.pi * B)⁻¹)).div ((hp.pow 2).mul ht)
    (by positivity)
  have he : w ^ (2 * Δ - 2) / (8 * Real.pi * B) =
      (4 * Real.pi * B)⁻¹ / (w ^ 2 * (2 * w ^ (-2 * Δ))) := by
    have h₁ : w ^ (2 * Δ - 2) = w ^ (2 * Δ) * (w ^ 2)⁻¹ := by
      rw [Real.rpow_sub hw, div_eq_mul_inv, ← Real.rpow_natCast w 2]
      norm_num
    have h₂ : w ^ (-2 * Δ) = (w ^ (2 * Δ))⁻¹ := by rw [neg_mul, Real.rpow_neg hw.le]
    have h₃ : w ^ (2 * Δ) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
    rw [h₁, h₂]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [he]
  refine hl.congr' ?_
  filter_upwards [hp.eventually_const_lt hw] with k hk
  have ha' : (a k).val ≠ 0 := (a k).property.ne'
  have hz : (z (a k)).val ≠ 0 := (z (a k)).property.ne'
  have hq : (p k : ℝ) ≠ 0 := by
    intro h0
    simp [h0] at hk
  have hg := (Threshold.twoPoint_pos hν (along i (2 * p k))).ne'
  change (4 * Real.pi * B)⁻¹ / (((a k).val * ((2 * p k : ℕ) : ℝ)) ^ 2 *
    ((z (a k)).val ^ 2 * twoPoint ν (along i (2 * p k)))) = _
  rw [strength]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_pow, mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
