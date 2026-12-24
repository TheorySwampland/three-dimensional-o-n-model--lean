module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Edge
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Transverse

/-! Move one unit of charge across an edge of the conditional circle system,
uniform-phase-diagram/arm/lift.md, (3). The radii at the two ends are at
least one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open PhaseDiagram LeeYang
open Plane (bracket charge coupling coupling_nonneg radius radius_nonneg radius_le_one split
  bracket_character bracket_add continuous_re_mul)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

/-- The second moment at one site times the two-point function to another site. -/
theorem bracket_transfer (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    bracket a b u v J h σ (fun x => XY.re (x i * x i)) *
        bracket a b u v J h σ (fun x => XY.re (x j / x i)) ≤
      bracket a b u v J h σ fun x => XY.re (x i * x j) := by
  have ha := QuantumFieldTheory.SpinField.OrderedPhase.Radial.rotor_association (charge u v)
    (coupling_nonneg (a := a) (b := b) u v hJ hh σ)
    (XY.evaluation i * XY.evaluation i) (XY.evaluation j / XY.evaluation i)
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at ha
  have hs : Continuous (fun x : I → Circle => XY.im (x i * x i) * XY.im (x j / x i)) :=
    (XY.continuous_im.comp ((continuous_apply i).mul (continuous_apply i))).mul
      (XY.continuous_im.comp ((continuous_apply j).div' (continuous_apply i)))
  have he : (fun x : I → Circle => XY.re (x i * x i) * XY.re (x j / x i)) =
      fun x => XY.re (x i * x j) + XY.im (x i * x i) * XY.im (x j / x i) := by
    funext x
    have hx : x i * x j = x i * x i * (x j / x i) := by rw [mul_assoc, mul_div_cancel]
    rw [hx, XY.real_mul (x i * x i)]
    ring
  refine LE.le.trans (b := bracket a b u v J h σ
    (fun x => XY.re (x i * x i) * XY.re (x j / x i))) ha ?_
  rw [he, bracket_add (continuous_re_mul i j) hs]
  exact add_le_of_nonpos_right (Plane.sine_bracket_nonpos hJ hh σ i j)

theorem re_div_comm (z w : Circle) : XY.re (z / w) = XY.re (w / z) := by
  rw [XY.real_div, XY.real_div]
  ring

/-- The constant of the local transfer. -/
def ratio (k : ℝ) : ℝ := k / 4 * Real.exp (-(2 * (k / 4))) / 2 / 2

theorem ratio_pos {k : ℝ} (hk : 0 < k) : 0 < ratio k := by
  unfold ratio
  positivity

theorem split_transfer (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) {k : ℝ} (hk : 0 ≤ k)
    (σ : I → Spin N) {i j : I} (hij : i ≠ j) {e : E} (he : (u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i))
    (hke : k ≤ J e) (hi : 1 / 2 ≤ radius a b (σ i)) (hj : 1 / 2 ≤ radius a b (σ j)) :
    ratio k * split a b u v J h σ i i ≤ split a b u v J h σ i j := by
  let A := coupling a b u v J h σ
  have hA (k : E ⊕ I) : 0 ≤ A k := coupling_nonneg u v hJ hh σ k
  have hu : 1 / 2 ≤ radius a b (σ (u e)) := by
    rcases he with he | he <;> rw [he.1] <;> assumption
  have hv : 1 / 2 ≤ radius a b (σ (v e)) := by
    rcases he with he | he <;> rw [he.2] <;> assumption
  have hs : k / 4 ≤ A (.inl e) := by
    have h1 : 1 / 2 * (1 / 2 : ℝ) ≤ radius a b (σ (u e)) * radius a b (σ (v e)) :=
      mul_le_mul hu hv (by norm_num) (radius_nonneg _)
    calc k / 4 = k * (1 / 2 * (1 / 2)) := by ring
      _ ≤ J e * (radius a b (σ (u e)) * radius a b (σ (v e))) :=
          mul_le_mul hke h1 (by norm_num) (hJ e)
  have hne : u e ≠ v e := by
    rcases he with he | he
    · rwa [he.1, he.2]
    · rw [he.1, he.2]
      exact hij.symm
  have h1 := edge_lower (u := u) (v := v) hA e hne (by positivity : 0 ≤ k / 4) hs
  rw [← bracket_character] at h1
  have h2 : bracket a b u v J h σ (fun x => XY.re (charge u v (.inl e) x)) =
      bracket a b u v J h σ (fun x => XY.re (x j / x i)) := by
    refine congrArg _ (funext fun x => ?_)
    rw [Plane.charge_edge]
    rcases he with he | he
    · rw [he.1, he.2, re_div_comm]
    · rw [he.1, he.2]
  rw [h2] at h1
  have h3 := bracket_transfer (a := a) (b := b) (u := u) (v := v) hJ hh σ i j
  have h4 : 0 ≤ bracket a b u v J h σ (fun x => XY.re (x i * x i)) :=
    (XY.fourier_nonneg _ hA (XY.evaluation i * XY.evaluation i)).trans_eq
      (bracket_character _ σ).symm
  let F := bracket a b u v J h σ (fun x => XY.re (x i * x i))
  let R := k / 4 * Real.exp (-(2 * (k / 4))) / 2
  have hR : 0 ≤ R := by positivity
  have h5 : F * R ≤ bracket a b u v J h σ fun x => XY.re (x i * x j) :=
    (mul_le_mul_of_nonneg_left h1 h4).trans h3
  have hri : 0 ≤ radius a b (σ i) := radius_nonneg _
  have hr1 : radius a b (σ i) ≤ 1 := radius_le_one _
  change R / 2 * (radius a b (σ i) * radius a b (σ i) * F) ≤ radius a b (σ i) * radius a b (σ j) * _
  calc R / 2 * (radius a b (σ i) * radius a b (σ i) * F)
      = radius a b (σ i) * (radius a b (σ i) * (1 / 2)) * (F * R) := by ring
    _ ≤ radius a b (σ i) * (1 * radius a b (σ j)) * (F * R) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hri) (mul_nonneg h4 hR)
        exact mul_le_mul hr1 hj (by norm_num) zero_le_one
    _ ≤ radius a b (σ i) * radius a b (σ j) * bracket a b u v J h σ (fun x => XY.re (x i * x j)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left h5 (mul_nonneg hri (radius_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
