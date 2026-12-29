module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Neighbor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Recover a finite-dimensional velocity from the actual radial mesh readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {l : Filter ℕ} [l.IsCountablyGenerated] {w ε : ℕ → ℝ} {Z : ℕ → E} {R : V →ₗ[ℝ] E}

/-- On steps above the error floor, the recovered velocity detects the
speed and reproduces the reading up to an arbitrarily small relative error. -/
theorem MeshReading.column (h : MeshReading l w ε (LinearMap.range R) Z)
    (hw : ∀ n, 0 < w n) (hi : Function.Injective R) :
    ∃ v : ℕ → V, (∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖v n‖) ∧
      ∀ η > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → ‖Z n - R (v n)‖ ≤ η * w n := by
  let L : E →L[ℝ] V := R.leftInverse.toContinuousLinearMap
  let A : V →L[ℝ] E := R.toContinuousLinearMap
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.comp L
  let v (n : ℕ) : V := L (Z n)
  have hP {y : E} (hy : y ∈ LinearMap.range R) : P y = 0 := by
    obtain ⟨x, rfl⟩ := hy
    change R x - R (L (R x)) = 0
    rw [show L (R x) = x from R.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) x, sub_self]
  have hresponse (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in l, 2 * ε n ≤ w n → ‖Z n - R (v n)‖ ≤ η * w n := by
    by_contra! hbad
    obtain ⟨n, hn, hbad⟩ := exists_seq_forall_of_frequently hbad
    obtain ⟨k, _, y, hy, _, hlim⟩ := h n hn (fun j => (hbad j).1)
    have ht : Tendsto (fun j => (w (n (k j)))⁻¹ • Z (n (k j))) atTop (𝓝 y) := by
      simpa only [Depth.move, add_zero, Int.toNat_natCast] using hlim 0
    have hu := ((P.continuous.tendsto y).comp ht).norm
    change Tendsto (fun j => ‖P ((w (n (k j)))⁻¹ • Z (n (k j)))‖) atTop (𝓝 ‖P y‖) at hu
    simp only [map_smul, hP hy, norm_zero] at hu
    have hlarge : ∀ᶠ j in atTop, η ≤ ‖(w (n (k j)))⁻¹ • P (Z (n (k j)))‖ := by
      refine Eventually.of_forall fun j => ?_
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (hw _).le), le_inv_mul_iff₀' (hw _)]
      exact (hbad (k j)).2.le
    exact hη.not_ge (ge_of_tendsto hu hlarge)
  obtain ⟨c, hc, hlow⟩ := h.lower hw
  have hA : 0 < ‖A‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨v, ⟨(c / 2) / (‖A‖ + 1), div_pos (half_pos hc) hA, ?_⟩, hresponse⟩
  filter_upwards [hlow, hresponse (c / 2) (half_pos hc)] with n hlo hresp hhigh
  have htriangle := norm_le_norm_add_norm_sub' (Z n) (R (v n))
  have hnorm : ‖R (v n)‖ ≤ (‖A‖ + 1) * ‖v n‖ :=
    A.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) (v n)
  rw [div_mul_eq_mul_div, div_le_iff₀' hA]
  linarith only [hlo hhigh, hresp hhigh, htriangle, hnorm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
