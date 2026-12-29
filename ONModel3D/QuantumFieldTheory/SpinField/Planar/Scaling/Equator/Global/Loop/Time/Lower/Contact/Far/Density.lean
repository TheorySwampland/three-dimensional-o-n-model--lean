module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Parts
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Block
import UniqueCFT.Entropy.SSA.Trace
import Mathlib.Tactic.Ring

/-! The two-copy density changes by at most four times the one-copy correlation bound in trace tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix UniqueCFT.Entropy
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw (trace_abs_norm)
open scoped Matrix.Norms.L2Operator Kronecker

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]

private theorem trace_sub_bound {E G T : Matrix L L ℝ}
    (hE : E.PosSemidef) (hG : G.PosSemidef) (hT : ‖T‖ ≤ 1) :
    |((E-G)*T).trace| ≤ E.trace+G.trace := by
  rw [Matrix.sub_mul,trace_sub,sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ((trace_abs_norm hE T).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hE.trace_nonneg))
    ((trace_abs_norm hG T).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hG.trace_nonneg))

theorem exchange_density (ρ : Matrix (I × J) (I × J) ℝ) (hρ : ρ.PosSemidef)
    (hr : ρ.trace = 1) {ε : ℝ} (hε : 0 ≤ ε) (hinfo : Mutual.info ρ ≤ ε^2/27)
    (T : Matrix ((I × J) × (I × J)) ((I × J) × (I × J)) ℝ) (hT : ‖T‖ ≤ 1) :
    |(((ρ ⊗ₖ ρ) - Matrix.reindex (exchange I J) (exchange I J) (ρ ⊗ₖ ρ))*T).trace| ≤ 4*ε := by
  let σ := Mutual.product ρ
  let e := exchange I J
  let R := ρ ⊗ₖ ρ
  let S := σ ⊗ₖ σ
  have hσ := Mutual.product_posSemidef hρ
  have hs : σ.trace = 1 := Mutual.trace_product hr
  obtain ⟨P,Q,hP,hQ,hd,hsmall⟩ := difference_parts ρ hρ hr hε hinfo
  let E := P ⊗ₖ ρ + σ ⊗ₖ P
  let G := Q ⊗ₖ ρ + σ ⊗ₖ Q
  have hE : E.PosSemidef := (hP.kronecker hρ).add (hσ.kronecker hP)
  have hG : G.PosSemidef := (hQ.kronecker hρ).add (hσ.kronecker hQ)
  have htr : E.trace+G.trace ≤ 2*ε := by
    simp only [E,G,trace_add,trace_kronecker,hr,hs,mul_one,one_mul]
    linarith only [hsmall]
  have hsplit : R-S = E-G := by
    have hh : R-S = (ρ-σ) ⊗ₖ ρ + σ ⊗ₖ (ρ-σ) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [R,S,Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
      ring
    change ρ-σ = P-Q at hd
    rw [hh,hd]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [E,G,Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
    ring
  have hdiff : R - reindex e e R = E-G - reindex e e (E-G) := by
    rw [← hsplit]
    have he : S.submatrix e.symm e.symm = S := exchange_product ρ
    change R - R.submatrix e.symm e.symm = R-S - (R-S).submatrix e.symm e.symm
    rw [show (R-S).submatrix e.symm e.symm =
      R.submatrix e.symm e.symm - S.submatrix e.symm e.symm from rfl,he]
    abel
  have h₁ := trace_sub_bound hE hG hT
  have h₂ : |((reindex e e (E-G))*T).trace| ≤ E.trace+G.trace := by
    have he := trace_sub_bound (hE.submatrix e.symm) (hG.submatrix e.symm) hT
    change |((reindex e e E-reindex e e G)*T).trace| ≤
      (reindex e e E).trace+(reindex e e G).trace at he
    rw [trace_reindex,trace_reindex] at he
    exact he
  change |((R-reindex e e R)*T).trace| ≤ 4*ε
  rw [hdiff,Matrix.sub_mul,trace_sub,sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [h₁,h₂,htr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
