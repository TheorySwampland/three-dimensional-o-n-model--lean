module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Stack
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Motion
import Mathlib.Tactic

/-! Pointwise cancellation of the linear part of the conditional log density. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Set Linear Coordinate

variable {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ]
    {u v : E → V} {J t : E → ℝ} {D b ℓ : ℝ} {d : V → ℝ}

theorem H_reverse (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (z p : κ × V → ℝ) (ℓ : ℝ) :
    -ℓ * baseLine u v J b d σ A z p - (-ℓ) ^ 2 * baseError D b d σ A z p ≤
      H u v J b d σ A (z + (-ℓ) • p) - H u v J b d σ A z := by
  rw [← baseLine_smul, ← baseError_smul]
  exact H_tangent h hb hd σ A z _

theorem H_cancel (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (z p : κ × V → ℝ) (hℓ : 0 < ℓ) :
    -(1 + ℓ) * baseError D b d σ A z p ≤
      H u v J b d σ A (z + p) - H u v J b d σ A z +
        ℓ⁻¹ * (H u v J b d σ A (z + (-ℓ) • p) - H u v J b d σ A z) := by
  rw [neg_mul, ← zero_sub]
  refine cancel_linear hℓ ?_ (H_reverse h hb hd σ A z p ℓ)
  rw [add_zero]
  exact H_tangent h hb hd σ A z p

/-- The exceptional-set penalty may be used to dominate the raised angular
gain by a single test function chosen independently of that set. -/
theorem H_cancel_raised (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (z p : κ × V → ℝ) (a : κ) (B : Finset V)
    (hℓ : 0 < ℓ) {U : (V → ℝ) → ℝ} {penalty : ℝ}
    (hU : ∀ w ∈ Icc 0 d, Amplify.A u v J t d B w - penalty ≤ U w) :
    let x := decode b d (replica z a)
    let q := replica p a
    testLine u v J t b d B x q - penalty - raisedError u v J t b d B x q -
        exceptional D B q - (1 + ℓ) * baseError D b d σ A z p ≤
      U (decode b d (replica (z + p) a)) + (H u v J b d σ A (z + p) - H u v J b d σ A z) +
        ℓ⁻¹ * (H u v J b d σ A (z + (-ℓ) • p) - H u v J b d σ A z) := by
  dsimp only
  refine cancel_linear hℓ ?_ (H_reverse h hb hd σ A z p ℓ)
  have hs := H_raised_tangent h t hb hd B σ A z p a
  have ht := hU _ (decode_mem_Icc hb hd (replica (z + p) a))
  dsimp only at hs
  linarith only [hs, ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
