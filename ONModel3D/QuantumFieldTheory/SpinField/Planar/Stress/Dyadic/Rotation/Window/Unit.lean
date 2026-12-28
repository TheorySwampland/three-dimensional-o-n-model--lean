module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! # Converting the continuum magnetic unit to the grid normalization -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : Law} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

/-- The box of twice the integer radius contains the variance-unit box. -/
theorem magneticUnit_le_varianceUnit (hν : IsFreeBoundaryState betaChi ν) {a : Spacing}
    (ha : a.val ≤ 1) :
    magneticUnit ν a.val⁻¹ ≤
      (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg a).val := by
  let hg := (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  have hp : 0 < a.val := a.property
  have hr : 0 < (meshRadius a : ℝ) := by exact_mod_cast meshRadius_pos a
  have hb : (meshRadius a : ℝ) ≤ a.val⁻¹ := by
    rw [meshRadius_eq_floor ha]
    exact Nat.floor_le (by positivity)
  have hc : meshRadius a ≤ 2 * ⌊a.val⁻¹⌋₊ := by rw [meshRadius_eq_floor ha]; omega
  have hd : 0 < (meshRadius a : ℝ) ^ 3 * susceptibility ν (meshRadius a) :=
    mul_pos (pow_pos hr _) (susceptibility_pos hg _)
  have hq : Grid.normalization ν a.val⁻¹ ≤ amplitude ν (meshRadius a) :=
    inv_anti₀ (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt
      (mul_le_mul (pow_le_pow_left₀ hr.le hb _) (susceptibility_mono hg hc)
        (susceptibility_pos hg _).le (by positivity)))
  rw [magneticUnit, inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hq (by positivity)

private theorem varianceUnit_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in (atBot : Filter Spacing),
      (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg a).val ≤
        B * (z a).val := by
  obtain ⟨_, U, _, hU, hu⟩ := probe_comparable hν hS plateau_ne_zero
  let d := Real.sqrt (∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure)
  have hd : 0 < d := Real.sqrt_pos.mpr (h.nondegenerate.2 0 plateau plateau_ne_zero)
  have ht : Tendsto (fun a => (z a).val * probeNorm ν S plateau a) atBot (𝓝 d) := by
    have ht := (h.convergence.2 2 (fun _ => componentTest 0 plateau)).2.2
    simp only [mixedMoment, Fin.prod_const] at ht
    exact ht.sqrt.congr fun a => by
      rw [second_law ν hS]
      exact Real.sqrt_sq (mul_nonneg (z a).property.le (Real.sqrt_nonneg _))
  refine ⟨U / (d/2), by positivity, ?_⟩
  filter_upwards [hu, ht.eventually_const_le (half_lt_self hd)] with a ha hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hd)]
  refine (mul_le_mul_of_nonneg_left hb (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg a).property.le).trans ?_
  rw [mul_left_comm, mul_comm U]
  exact mul_le_mul_of_nonneg_left ha.2 (z a).property.le

/-- The same pair estimate works simultaneously for every magnetic order. -/
def PairBound (ν : Law) (R p C : ℝ) : Prop :=
  ∀ x y : Point 2, x ≠ y →
    magneticUnit ν R ^ 2 * twoPoint ν (site R x - site R y) ≤
      C * (1 + radius (x-y) ^ (-2*p))

private theorem compare_radius {x : Point 2} (hx : x ≠ 0) (hp : 0 < p) :
    1 + ‖x‖ ^ (-(2*p)) ≤ (2 : ℝ) ^ (2*p) * (1 + radius x ^ (-2*p)) := by
  have hq := norm_pos_iff.mpr hx
  have h₁ := Real.rpow_le_rpow_of_nonpos (hq.trans_le (Collision.norm_le_radius x))
    (Collision.Ring.radius_le_two_norm x) (show -(2*p) ≤ 0 by linarith)
  rw [Real.mul_rpow zero_le_two hq.le, Real.rpow_neg zero_le_two, inv_mul_le_iff₀
    (Real.rpow_pos_of_pos two_pos _)] at h₁
  rw [mul_add, mul_one, neg_mul]
  exact add_le_add (Real.one_le_rpow one_le_two (by positivity)) h₁

theorem pairBound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : Δ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in (atTop : Filter ℝ), PairBound ν R p C := by
  obtain ⟨B, hB, h₁⟩ := varianceUnit_le hν hS h
  obtain ⟨A, hA, h₂⟩ := magnetic_lattice_bound hν hS h (mul_lt_mul_of_pos_left hp two_pos)
  obtain ⟨a, ha⟩ := eventually_atBot.mp (h₁.and h₂)
  have hp' : 0 < p := by linarith [h.lower]
  refine ⟨B ^ 2 * A * (2 : ℝ) ^ (2*p), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a.val⁻¹, eventually_ge_atTop (1 : ℝ)] with R hR hR' x y hxy
  have hr : 0 < R := by linarith
  let b : Spacing := ⟨R⁻¹, inv_pos.mpr hr⟩
  have hb : b ≤ a := (inv_le_comm₀ hr a.property).mpr hR
  have hba := ha b hb
  have hmag : magneticUnit ν R ≤ B * (z b).val := by
    have h₃ := magneticUnit_le_varianceUnit hν (a := b) ((inv_le_one₀ hr).mpr hR')
    rw [show b.val⁻¹ = R from inv_inv _] at h₃
    exact h₃.trans hba.1
  have hq := Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hxy)
    (site_gap hr x y) (show -(2*p) ≤ 0 by linarith)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (magneticUnit_nonneg ν hr.le) hmag 2)
    (Threshold.twoPoint_nonneg hν _)).trans ?_
  rw [mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hba.2 _) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, mul_assoc (B^2 * A)]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hq).trans
    (compare_radius (sub_ne_zero.mpr hxy) hp')) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
