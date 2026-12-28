module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Contraction

/-! The scalar radial majorant at energy e is itself a contraction.
A nonnegative limit below that majorant is read by one functional of
norm at most one, with a common operator and initial vector for all j. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror

open Filter
open scoped Topology

def scalar (a : ℝ) : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ

theorem apply_scalar (a x : ℝ) : scalar a x = a*x := rfl

theorem norm_scalar {a : ℝ} (ha : 0 ≤ a) : ‖scalar a‖ ≤ a := by
  rw [scalar,norm_smul,Real.norm_of_nonneg ha]
  exact mul_le_of_le_one_right ha ContinuousLinearMap.norm_id_le

theorem scalar_pow (e x : ℝ) (j : ℕ) :
    (scalar ((2:ℝ)^(-e)) ^ j) x = ((2:ℝ)^j)^(-e) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, apply_scalar, ih, pow_succ' (2:ℝ),
      Real.mul_rpow (by positivity) (by positivity), mul_assoc]

def line (e : ℝ) {D : ℝ} (hD : 1 ≤ D) : Ball ℝ e D where
  step := scalar ((2:ℝ)^(-e))
  vector := D
  contract := norm_scalar (by positivity)
  size := (Real.norm_of_nonneg (zero_le_one.trans hD)).le

theorem read_line {e D w : ℝ} {j : ℕ} (hD : 1 ≤ D)
    (hw : 0 ≤ w) (hb : w^2 ≤ D^2 * (((2:ℝ)^j)^(-e))^2) :
    ∃ F : ℝ →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧ w = F (((line e hD).step ^ j) (line e hD).vector) := by
  let v := ((2:ℝ)^j)^(-e)*D
  have hv : 0 < v := by unfold v; positivity
  have hu : w ≤ v := by
    apply le_of_sq_le_sq _ hv.le
    simpa only [v, mul_pow, mul_comm (D^2)] using hb
  refine ⟨scalar (w/v), (norm_scalar (div_nonneg hw hv.le)).trans ((div_le_one hv).mpr hu), ?_⟩
  rw [line, scalar_pow, apply_scalar]
  exact (div_mul_cancel₀ w hv.ne').symm

theorem select {X : ℕ → ℝ} (hx : ∀ i, 0 ≤ X i)
    (hb : IsBoundedUnder (· ≤ ·) atTop X) :
    ∃ w ≥ (0 : ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (X ∘ φ) atTop (𝓝 w) := by
  obtain ⟨B,hB⟩ := hb
  change ∀ᶠ i in atTop, X i ≤ B at hB
  have hi : ∀ᶠ i in atTop, X i ∈ Set.Icc 0 B := hB.mono fun i hu => ⟨hx i,hu⟩
  obtain ⟨w,hw,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hi.frequently
  exact ⟨w,hw.1,φ,hφ,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror
end
