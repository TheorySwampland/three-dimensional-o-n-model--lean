module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cutoff

/-! The two central insertions in (10) may carry distinct labels.
Only the endpoint errors enter the real-axis estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- The adjoint in the first insertion writes the real-axis matrix
element with one cutoff applied to each side. -/
def pair (L V : ℂ → H) (Q₁ Q₂ Q₃ : ℂ → Op) (A D : Op) (z : ℂ) : ℂ :=
  ⟪L (conj z), Q₁ z (A.adjoint (Q₂ z (D (Q₃ z (V z)))))⟫_ℂ

variable {L V : ℂ → H} {Q₁ Q₂ Q₃ : ℂ → (H →L[ℂ] H)} {A D : H →L[ℂ] H}

theorem pair.real (x : ℝ) :
    pair L V Q₁ Q₂ Q₃ A D x =
      ⟪A ((Q₁ x).adjoint (L x)), Q₂ x (D (Q₃ x (V x)))⟫_ℂ := by
  rw [pair,Complex.conj_ofReal,← (Q₁ (x : ℂ)).adjoint_inner_left,A.adjoint_inner_right]

theorem pair.diff (A D : Op) {z : ℂ} (hL : DifferentiableAt ℂ L (conj z))
    (hV : DifferentiableAt ℂ V z) (h₁ : DifferentiableAt ℂ Q₁ z)
    (h₂ : DifferentiableAt ℂ Q₂ z) (h₃ : DifferentiableAt ℂ Q₃ z) :
    DifferentiableAt ℂ (pair L V Q₁ Q₂ Q₃ A D) z := by
  have h : DifferentiableAt ℂ (fun u => innerSL ℂ (L (conj u))) z :=
    hL.comp_semilinear₂ (innerSL ℂ) (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  apply h.clm_apply
  exact h₁.clm_apply (A.adjoint.differentiableAt.comp z
    (h₂.clm_apply (D.differentiableAt.comp z (h₃.clm_apply hV))))

omit [CompleteSpace H] in
private theorem contract {T : Op} (hT : ‖T‖ ≤ 1) (u : H) : ‖T u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using T.le_of_opNorm_le hT u

theorem pair.size {M R : ℝ} (hA : ‖A‖ ≤ R) (hD : ‖D‖ ≤ R) {z : ℂ}
    (hL : ‖L (conj z)‖ ≤ M) (hV : ‖V z‖ ≤ M)
    (h₁ : ‖Q₁ z‖ ≤ 1) (h₂ : ‖Q₂ z‖ ≤ 1) (h₃ : ‖Q₃ z‖ ≤ 1) :
    ‖pair L V Q₁ Q₂ Q₃ A D z‖ ≤ M^2 * R^2 := by
  have hM := (norm_nonneg _).trans hL
  have hR := (norm_nonneg _).trans hA
  have hAA : ‖A.adjoint‖ ≤ R := (ContinuousLinearMap.adjoint.norm_map A).trans_le hA
  apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
  calc
    _ ≤ ‖L (conj z)‖ * (R * (R * ‖V z‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (contract h₁ _).trans
      apply (A.adjoint.le_of_opNorm_le hAA _).trans
      apply mul_le_mul_of_nonneg_left _ hR
      apply (contract h₂ _).trans
      exact (D.le_of_opNorm_le hD _).trans (mul_le_mul_of_nonneg_left (contract h₃ _) hR)
    _ ≤ M * (R * (R * M)) := by gcongr
    _ = M^2 * R^2 := by ring

omit [CompleteSpace H] in
/-- Separate the errors of the two real insertions before using their
first moment bounds. No product of unbounded operators occurs. -/
theorem pair.error {Q : Op} (hQ : ‖Q‖ ≤ 1) {u v x y : H} {B C t : ℝ}
    (hB : 0 ≤ B) (ht : t ≤ 1)
    (hu : ‖u‖ ≤ C * Real.sqrt B) (hv : ‖v‖ ≤ C * Real.sqrt B)
    (hx : ‖x-u‖ ≤ Real.sqrt B * t) (hy : ‖y-v‖ ≤ Real.sqrt B * t) :
    ‖⟪x,Q y⟫_ℂ - ⟪u,Q v⟫_ℂ‖ ≤ (2*C+1)*B*t := by
  have he : ⟪x,Q y⟫_ℂ - ⟪u,Q v⟫_ℂ =
      ⟪x-u,Q y⟫_ℂ + ⟪u,Q (y-v)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  have hy' : ‖y‖ ≤ Real.sqrt B + C * Real.sqrt B := by
    apply (norm_le_norm_sub_add y v).trans
    exact add_le_add (hy.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht)) hv
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans
  calc
    _ ≤ Real.sqrt B * t * (Real.sqrt B + C * Real.sqrt B) +
        C * Real.sqrt B * (Real.sqrt B * t) := by
      exact add_le_add (mul_le_mul hx ((contract hQ y).trans hy') (norm_nonneg _)
        ((norm_nonneg _).trans hx)) (mul_le_mul hu ((contract hQ _).trans hy) (norm_nonneg _)
        ((norm_nonneg _).trans hu))
    _ = (2*C+1) * (Real.sqrt B)^2 * t := by ring
    _ = _ := by rw [Real.sq_sqrt hB]

/-- Deduce (11) from the two real point-word estimates (7) and (8),
the endpoint control (9) and the contractive holomorphic links. -/
theorem pair.cutoff {M R w b B C c : ℝ} {p : ℝ → ℂ}
    (hB : 0 ≤ B) (hc : 0 < c) (hA : ‖A‖ ≤ R) (hD : ‖D‖ ≤ R)
    (hd : ∀ z ∈ pane w b,
      DifferentiableAt ℂ L (conj z) ∧ DifferentiableAt ℂ V z ∧
      DifferentiableAt ℂ Q₁ z ∧ DifferentiableAt ℂ Q₂ z ∧ DifferentiableAt ℂ Q₃ z)
    (hs : ∀ z ∈ pane w b,
      ‖L (conj z)‖ ≤ M ∧ ‖V z‖ ≤ M ∧ ‖Q₁ z‖ ≤ 1 ∧ ‖Q₂ z‖ ≤ 1 ∧ ‖Q₃ z‖ ≤ 1)
    (hb : 0 < b)
    (he : ∀ x : ℝ, |x| < w → ∃ u v : H,
      p x = ⟪u,Q₂ x v⟫_ℂ ∧ ‖u‖ ≤ C * Real.sqrt B ∧ ‖v‖ ≤ C * Real.sqrt B ∧
      ‖A ((Q₁ x).adjoint (L x)) - u‖ ≤
        Real.sqrt B * Real.exp (-c * Real.exp (R^2/(16*B))) ∧
      ‖D (Q₃ x (V x)) - v‖ ≤ Real.sqrt B * Real.exp (-c * Real.exp (R^2/(16*B)))) :
    CutoffBound p w b B M (2*C+1) c R (pair L V Q₁ Q₂ Q₃ A D) := by
  constructor
  · intro z hz
    obtain ⟨hl,hv,h₁,h₂,h₃⟩ := hd z hz
    exact pair.diff A D hl hv h₁ h₂ h₃
  · intro z hz
    obtain ⟨hl,hv,h₁,h₂,h₃⟩ := hs z hz
    exact pair.size hA hD hl hv h₁ h₂ h₃
  · intro x hx
    obtain ⟨u,v,hp,hu,hv,ha,hd⟩ := he x hx
    have h₂ := (hs _ (window.subset w b (window.real hb hx))).2.2.2.1
    rw [pair.real,hp]
    exact pair.error h₂ hB (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.exp_nonneg _))) hu hv ha hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
