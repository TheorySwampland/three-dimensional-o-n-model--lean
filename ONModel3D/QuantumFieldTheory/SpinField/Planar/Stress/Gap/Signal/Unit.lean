module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Comparison of the magnetic table unit with the field unit

The axial two-point function at the observation radius has a strictly
positive physical limit. Its lattice upper bound in terms of the box
sum therefore supplies the required lower bound for that sum.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

def size (v : ℝ) (n : ℕ) : ℕ := 64 * ⌊v * n⌋₊

def scale (z : Spacing → Spacing) (n : ℕ) : ℝ :=
  (mesh n).val ^ 3 * (z (mesh n)).val

theorem scale_pos (z : Spacing → Spacing) (n : ℕ) : 0 < scale z n :=
  mul_pos (pow_pos (mesh n).property _) (z _).property

theorem size_limit (hn : Tendsto n atTop atTop) (hv : 0 < v) :
    Tendsto (fun j => (size v (n j) : ℝ) / n j) atTop (𝓝 (64 * v)) := by
  have he : Tendsto (fun j => (⌊v * n j⌋₊ : ℝ) / n j) atTop (𝓝 v) :=
    (tendsto_nat_floor_mul_div_atTop hv.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  simpa only [size, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using he.const_mul 64

theorem size_grows (hn : Tendsto n atTop atTop) (hv : 0 < v) :
    Tendsto (fun j => size v (n j)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 64))
    (fraction_grows hn hv)

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) : 0 < unit ν r :=
  Real.sqrt_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr hr) _) (Threshold.boxSum_pos hν r))

private theorem axial_lower (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hv : 0 < v) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop,
      d ≤ (z (mesh (n j))).val ^ 2 * Threshold.axial ν (size v (n j)) := by
  let y := (64 * v) • axis (d := 2) 0
  let p (j : ℕ) : Site := Pi.single 0 (size v (n j) : ℤ)
  have hy : y ≠ 0 := smul_ne_zero (by positivity : 64 * v ≠ 0) (by
    intro he
    simpa [axis] using congrFun he 0)
  have hl : Tendsto (fun j => position (mesh (n j)) (p j)) atTop (𝓝 y) := by
    refine ((size_limit hn hv).smul_const (axis (d := 2) 0)).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    funext i
    by_cases hi : i = 0
    · subst i
      simp [position, axis, p, mesh_val hj, div_eq_inv_mul]
    · simp [position, axis, p, hi]
  have ht : Tendsto (fun j => position (mesh (n j)) ∘ ![0, p j]) atTop
      (𝓝 (![0, y] : Config 2 2)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · change Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0)
      have hz (a : Spacing) : position a 0 = 0 := by funext k; simp [position]
      simp only [hz]
      exact tendsto_const_nhds
    · exact hl
  have hg := spinKernelLimit_of_conformal hν hS h 2 ![0,0] ![0,y]
    (Matrix.injective_pair_iff_ne.mpr hy.symm) (mesh ∘ n) (mesh_vanishing.comp hn)
    (fun j => ![0, p j]) ht
  have hp : 0 < K 2 ![0,0] ![0,y] := by
    erw [h.normalization _ _ _ _ hy.symm, ite_eq_left rfl]
    exact Real.rpow_pos_of_pos (Geometry.radius_pos (sub_ne_zero.mpr hy.symm)) _
  obtain ⟨d, hd, hd'⟩ := exists_between hp
  refine ⟨d, hd, ?_⟩
  have hi := Mesh.input_of_free hν
  filter_upwards [hg.eventually_const_le hd'] with j hj
  exact hj.trans (mul_le_mul_of_nonneg_left (spinMoment_pair_le hi.symmetric
    hi.reflected.stationary hi.positive.twoPoint_nonneg ![0,0] (p j)) (sq_nonneg _))

private theorem compare_unit (hν : IsFreeBoundaryState betaChi ν) {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r)
    (h : d ≤ b ^ 2 * Threshold.axial ν r) :
    (unit ν r)⁻¹ ≤ Real.sqrt (pointDecayConstant / d) * b / (r : ℝ) ^ 3 := by
  have hc := pointDecayConstant_pos
  have hu := unit_pos hν hr
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have ha := h.trans (mul_le_mul_of_nonneg_left (Threshold.axial_upper hν hr) (sq_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at ha
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hu]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    show (unit ν r) ^ 2 = (r : ℝ) ^ 3 * boxSum ν r from Real.sq_sqrt
      (mul_nonneg (by positivity) (Threshold.boxSum_pos hν r).le)]
  field_simp
  linarith only [ha]

theorem unit_bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hv : 0 < v) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
      (unit ν (size v (n j)))⁻¹ ≤ L * scale z (n j) := by
  obtain ⟨d, hd, hh⟩ := axial_lower hν hS h hn hv
  obtain ⟨U, hU, hcover⟩ := fraction_covers hn hv
  have hc := pointDecayConstant_pos
  refine ⟨Real.sqrt (pointDecayConstant / d) * (U : ℝ)^3, by positivity, ?_⟩
  filter_upwards [hh, hcover, hn.eventually (eventually_gt_atTop 0),
    (size_grows hn hv).eventually (eventually_gt_atTop 0)] with j hj hu hj' hs
  have hr : (n j : ℝ) ≤ U * (size v (n j) : ℝ) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)))
  apply (compare_unit hν (z (mesh (n j))).property hd hs hj).trans
  have ht : 0 < (z (mesh (n j))).val := (z (mesh (n j))).property
  have hnp : 0 < (n j : ℝ) := Nat.cast_pos.mpr hj'
  have hsp : 0 < (size v (n j) : ℝ) := Nat.cast_pos.mpr hs
  rw [scale, mesh_val hj']
  field_simp
  simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
