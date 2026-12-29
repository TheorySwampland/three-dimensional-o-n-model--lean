module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Entropy
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-! Mutual information bounds the total trace of the two spectral parts of the correlation matrix. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix Unitary UniqueCFT.Entropy
open scoped Matrix.Norms.L2Operator

variable {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype E] [DecidableEq E]

private theorem spectral_parts (D : Matrix E E ℝ) (hD : D.IsHermitian) :
    ∃ P Q Z : Matrix E E ℝ, P.PosSemidef ∧ Q.PosSemidef ∧ D = P-Q ∧
      ‖Z‖ ≤ 1 ∧ (D*Z).trace = P.trace+Q.trace := by
  let d := hD.eigenvalues
  let rot := Unitary.conjStarAlgAut ℝ _ hD.eigenvectorUnitary
  let pos (i : E) := max (d i) 0
  let neg (i : E) := max (-d i) 0
  let sign (i : E) : ℝ := if 0 ≤ d i then 1 else -1
  have hd : D = rot (diagonal d) := hD.spectral_theorem
  have hp (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) : (rot (diagonal f)).PosSemidef := by
    rw [Unitary.conjStarAlgAut_apply]
    exact (posSemidef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same _
  have hdiff : d = pos - neg := by
    funext i
    change d i = max (d i) 0 - max (-d i) 0
    by_cases hi : 0 ≤ d i
    · simp [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi)]
    · have hn : d i ≤ 0 := le_of_not_ge hi
      simp [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
  have hsign : d * sign = pos + neg := by
    funext i
    change d i * (if 0 ≤ d i then 1 else -1) = max (d i) 0 + max (-d i) 0
    by_cases hi : 0 ≤ d i
    · simp [hi]
    · have hn : d i ≤ 0 := le_of_not_ge hi
      simp [hi,max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
  refine ⟨rot (diagonal pos),rot (diagonal neg),rot (diagonal sign),
    hp pos (fun _ => le_max_right _ _),hp neg (fun _ => le_max_right _ _),?_,?_,?_⟩
  · rw [hd,← map_sub]
    calc
      rot (diagonal d) = rot (diagonal (fun i => pos i - neg i)) := congrArg (rot ∘ diagonal) hdiff
      _ = _ := by rw [diagonal_sub]
  · rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [sign]
    split <;> simp
  · rw [hd,← map_mul,diagonal_mul_diagonal]
    change (rot (diagonal (d * sign))).trace = _
    rw [hsign]
    change (rot (diagonal fun i => pos i + neg i)).trace = _
    rw [← diagonal_add pos neg,map_add,trace_add]

theorem difference_parts (ρ : Matrix (I × J) (I × J) ℝ) (hρ : ρ.PosSemidef)
    (hr : ρ.trace = 1) {ε : ℝ} (hε : 0 ≤ ε) (hinfo : Mutual.info ρ ≤ ε^2/27) :
    ∃ P Q : Matrix (I × J) (I × J) ℝ, P.PosSemidef ∧ Q.PosSemidef ∧
      ρ-Mutual.product ρ = P-Q ∧ P.trace+Q.trace ≤ ε := by
  have hσ := Mutual.product_posSemidef hρ
  obtain ⟨P,Q,Z,hP,hQ,hD,hZ,htr⟩ := spectral_parts _ (hρ.isHermitian.sub hσ.isHermitian)
  have he := (Decay.information_square ρ hρ hr Z hZ).trans hinfo
  have hab : |(ρ * Z).trace - (Mutual.product ρ * Z).trace| ≤ ε := by
    apply (sq_le_sq₀ (abs_nonneg _) hε).mp
    rw [sq_abs]
    linarith only [he]
  rw [Matrix.sub_mul,trace_sub] at htr
  exact ⟨P,Q,hP,hQ,hD,htr ▸ (le_abs_self _).trans hab⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
