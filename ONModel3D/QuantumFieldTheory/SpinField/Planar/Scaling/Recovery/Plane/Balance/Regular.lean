module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Cost

/-! Positive regularization leaves the weighted trace bound valid on singular densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q a b : Matrix I I ℝ}

def perturb (A : Matrix I I ℝ) (s : ℝ) := A + s • (1 : Matrix I I ℝ)

omit [Fintype I] in
theorem perturb_pos (h : 0 ≤ P) {s : ℝ} (hs : 0 < s) : (perturb P s).PosDef :=
  PosDef.posSemidef_add h.posSemidef (PosDef.one.smul hs)

omit [Fintype I] in
theorem le_perturb (P : Matrix I I ℝ) {s : ℝ} (hs : 0 < s) : P ≤ perturb P s :=
  le_add_of_nonneg_right (PosDef.one.smul hs).posSemidef.nonneg

omit [Fintype I] in
theorem perturb_limit (P : Matrix I I ℝ) : Tendsto (perturb P) (𝓝[>] 0) (𝓝 P) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold perturb
  simpa only [zero_smul,add_zero] using
    (ht.smul_const (1 : Matrix I I ℝ)).const_add P

theorem weighted (hp : 0 ≤ P) (hq : 0 ≤ Q) (ha : a.PosDef) (hb : b.PosDef) :
    fidelity P Q ^ 4 ≤ a.trace * b.trace *
      nuclear ((CFC.sqrt a)⁻¹ * (P*Q) * (CFC.sqrt b)⁻¹) ^ 2 := by
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hf := fidelity_limit (perturb_limit P) (perturb_limit Q)
    (hs.mono fun _ h => (perturb_pos hp h).posSemidef.nonneg)
    (hs.mono fun _ h => (perturb_pos hq h).posSemidef.nonneg) hp hq
  have hg := ((((perturb_limit P).mul (perturb_limit Q)).const_mul (CFC.sqrt a)⁻¹).mul_const
    (CFC.sqrt b)⁻¹)
  exact le_of_tendsto_of_tendsto (hf.pow 4)
    (((continuous_nuclear.continuousAt.tendsto.comp hg).pow 2).const_mul (a.trace * b.trace))
    (hs.mono fun _ h => weighted_definite (perturb_pos hp h) (perturb_pos hq h) ha hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
