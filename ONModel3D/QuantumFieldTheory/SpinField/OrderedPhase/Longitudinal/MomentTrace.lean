module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMean
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RatioWard
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SphereTrace
import Mathlib.Tactic.Ring

/-! The three sphere identities for the single-site moments in
longitudinal-zero/proof.md, lines 145–157. Interchanging transverse axes
identifies their square contributions. Differentiating a transverse cubic
times a second coordinate supplies the factor three in the fourth moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem axisMean_sphere (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : Spin N → ℝ} (hF : Continuous F) :
    axisMean ν F = ∑ a : Fin N, axisMean ν (F * axisValue a ^ 2) := by
  have hi (a : Fin N) : Integrable (fun σ => (F * axisValue a ^ 2) (σ 0)) ν.toMeasure :=
    ((hF.mul ((degree_axisValue a).isPolynomial.continuous.pow 2)).comp
      (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold axisMean
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change F (σ 0) = ∑ a : Fin N, (F * axisValue a ^ 2) (σ 0)
  rw [← Finset.sum_apply, ← Finset.mul_sum, sum_axisValue_sq, mul_one]

private theorem axial_moment (hν : Face.IsMaximal β x ν) (hN : 4 ≤ N.val)
    (hβ : 0 < β) (hxy : x ≠ y) (k : ℕ) :
    axisMean ν (axisValue x ^ k) = axisMean ν (axisValue x ^ (k+2)) +
      ((N.val : ℝ) - 1) * axisMean ν (axisValue x ^ k * axisValue y ^ 2) := by
  have he (a : Fin N) (ha : a ∈ Finset.univ.erase x) :
      axisMean ν (axisValue x ^ k * axisValue a ^ 2) =
        axisMean ν (axisValue x ^ k * axisValue y ^ 2) := by
    by_cases hay : a = y
    · rw [hay]
    have hxa := (Finset.mem_erase.mp ha).1.symm
    have hc : (0 : ℝ)^2 + 1^2 = 1 := by norm_num
    rw [← axisMean_rotate hν (by omega) hβ (oblique hay hc)
      (oblique_other hay hc hxa hxy) (axisValue x ^ k * axisValue a ^ 2)]
    congr 1
    funext s
    change (oblique hay hc s.val x)^k * (oblique hay hc s.val a)^2 =
      (s.val x)^k * (s.val y)^2
    rw [oblique_other hay hc hxa hxy, oblique_first hay hc, zero_mul, one_mul, zero_add]
  have hx : Continuous (axisValue x ^ k) := (degree_axisValue x).isPolynomial.continuous.pow k
  rw [axisMean_sphere ν hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (show 1 ≤ N.val by omega), Nat.cast_one, pow_add]

private theorem transverse_fourth (hν : Face.IsMaximal β x ν) (hN : 4 ≤ N.val)
    (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    axisMean ν (axisValue y ^ 2 * axisValue z ^ 2) = axisMean ν (axisValue y ^ 4) / 3 := by
  have hd : RotationDerivative (axisGenerator y z) (axisValue y ^ 3)
      (fun s => -(3 : ℝ) * axisValue z s * (axisValue y ^ 2) s) := by
    refine ((axisDerivative_first hyz).pow 3).congr_deriv fun s => ?_
    simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    ring
  have he := axisMean_transverse_product hν (by omega) hβ hxy hxz hyz
    (d := 3) (R := axisValue y ^ 2) hd ((degree_axisValue y).isPolynomial.continuous.pow 2)
  rw [← pow_succ' (axisValue y) 3, mul_comm (axisValue z ^ 2)] at he
  exact (eq_div_iff (by norm_num)).mpr ((mul_comm _ _).trans he.symm)

theorem moment_trace (hν : Face.IsMaximal β x ν) (hN : 4 ≤ N.val) (hβ : 0 < β)
    (hxy : x ≠ y) :
    spontaneousMagnetization N β = axisMean ν (axisValue x ^ 3) +
      ((N.val : ℝ) - 1) * axisMean ν (axisValue x * axisValue y ^ 2) ∧
    axisMean ν (axisValue x ^ 2) = axisMean ν (axisValue x ^ 4) +
      ((N.val : ℝ) - 1) * axisMean ν (axisValue x ^ 2 * axisValue y ^ 2) ∧
    axisMean ν (axisValue y ^ 2) = axisMean ν (axisValue x ^ 2 * axisValue y ^ 2) +
      axisMean ν (axisValue y ^ 4) + ((N.val : ℝ) - 2) * (axisMean ν (axisValue y ^ 4) / 3) := by
  refine ⟨?_, axial_moment hν hN hβ hxy 2, ?_⟩
  · simpa only [pow_one, axisMean_first hν] using axial_moment hν hN hβ hxy 1
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩
  have he (z : Fin N) (hz : z ∈ (Finset.univ.erase x).erase y) :
      axisMean ν (axisValue y ^ 2 * axisValue z ^ 2) = axisMean ν (axisValue y ^ 4) / 3 :=
    transverse_fourth hν hN hβ hxy (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm
      (Finset.mem_erase.mp hz).1.symm
  have hc : ((Finset.univ.erase x).erase y).card = N.val - 2 := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  have hY : Continuous (axisValue y ^ 2) := (degree_axisValue y).isPolynomial.continuous.pow 2
  rw [axisMean_sphere ν hY, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ hy, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
    hc, Nat.cast_sub (show 2 ≤ N.val by omega), Nat.cast_ofNat,
    mul_comm (axisValue y ^ 2) (axisValue x ^ 2), ← pow_add, ← add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
