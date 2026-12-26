module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Cancel
import Mathlib.Tactic

/-! Combined tangent comparison for the same forward and reverse changes
of variables. Only the displayed quadratic terms remain after cancellation. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Set Linear Coordinate

variable {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ]
    {u v : E → V} {J t : E → ℝ} {D b ℓ s q C : ℝ} {d : V → ℝ}
    {g : (V → ℝ) → V → ℝ} {L : Matrix κ κ ℝ}

/-- Test contribution after subtracting all errors paid by the replica perturbation. -/
def lowerBound (u v : E → V) (J t : E → ℝ) (D b : ℝ) (d : V → ℝ)
    (σ : κ → ℝ) (A : κ → V → ℝ) (a : κ) (B : Finset V) (penalty ℓ : ℝ)
    (g : (V → ℝ) → V → ℝ) (z p : κ × V → ℝ) : ℝ :=
  let x := decode b d (replica z a)
  testLine u v J t b d B x (replica p a) - penalty -
    (1 + ℓ) * (baseError D b d σ A z p + jacobianError g z) -
    raisedError u v J t b d B x (replica p a) - exceptional D B (replica p a)

variable [DecidableEq κ]

theorem shifted_base (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (hL : Dissipative L q) (hg : FieldBound g s C)
    (hC : 3 + C ≤ q) (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s))
    {z : κ × V → ℝ} (hz : ∀ c, DifferentiableAt ℝ g (replica z c)) :
    -(1 + ℓ) * (baseError D b d σ A z (displacement L s g z) + jacobianError g z) ≤
      Change.shifted (experiment L s g 1) (H u v J b d σ A) (fun _ => 0) z +
        ℓ⁻¹ * Change.shifted (experiment L s g (-ℓ)) (H u v J b d σ A) (fun _ => 0) z := by
  have hf := H_cancel h hb hd σ A z (displacement L s g z) hℓ
  have hj := log_det_cancel hL hg hC hs hℓ hr hz
  simp only [Change.shifted, experiment_apply, one_smul]
  linarith only [hf, hj]

theorem shifted_raised (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (a : κ) (B : Finset V)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s))
    {z : κ × V → ℝ} (hz : ∀ c, DifferentiableAt ℝ g (replica z c))
    {U : (V → ℝ) → ℝ} {penalty : ℝ}
    (hU : ∀ w ∈ Icc 0 d, Amplify.A u v J t d B w - penalty ≤ U w) :
    lowerBound u v J t D b d σ A a B penalty ℓ g z (displacement L s g z) ≤
      Change.shifted (experiment L s g 1) (H u v J b d σ A)
        (fun z => U (decode b d (replica z a))) z +
      ℓ⁻¹ * Change.shifted (experiment L s g (-ℓ)) (H u v J b d σ A) (fun _ => 0) z := by
  have hf := H_cancel_raised h hb hd σ A z (displacement L s g z) a B hℓ hU
  have hj := log_det_cancel hL hg hC hs hℓ hr hz
  dsimp only at hf
  simp only [lowerBound, Change.shifted, experiment_apply, one_smul]
  linarith only [hf, hj]

theorem transform_raised (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (a : κ) (B : Finset V)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s))
    {w : κ × V → ℝ}
    (hw : ∀ c, DifferentiableAt ℝ g (encode b d (replica w c)))
    {U : (V → ℝ) → ℝ} {penalty : ℝ}
    (hU : ∀ x ∈ Icc 0 d, Amplify.A u v J t d B x - penalty ≤ U x) :
    let d' := fun p : κ × V => d p.2
    let z := encode b d' w
    lowerBound u v J t D b d σ A a B penalty ℓ g z (displacement L s g z) ≤
      Change.transform b d' (experiment L s g 1) (H u v J b d σ A)
        (fun w => U (replica w a)) w +
      ℓ⁻¹ * Change.transform b d' (experiment L s g (-ℓ)) (H u v J b d σ A) (fun _ => 0) w :=
  shifted_raised h hb hd σ A a B hL hg hC hs hℓ hr
    (z := encode b (fun p : κ × V => d p.2) w) hw hU

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
