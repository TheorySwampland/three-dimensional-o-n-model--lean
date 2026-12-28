module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sign
import Mathlib.Tactic.Ring

/-! The reflection norm of the excess density is a combination of
the free, singly pinned and doubly pinned partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ}
    {F G W : (I → Circle) → ℝ} {β M : ℝ}

omit [DecidableEq I] in
private theorem integrable_coupled (T : Finset I) (β : ℝ) (hf : Continuous F) (hg : Continuous G) :
    Integrable (fun z : Pair I => F z.1 * G z.2 * Real.exp (seam T β z))
      ((XY.product I).prod (XY.product I)) :=
  (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).mul
    (continuous_seam T β).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [DecidableEq I] in
theorem coupled_swap (T : Finset I) (β : ℝ) (hf : Continuous F) (hg : Continuous G) :
    coupled T β F G = coupled T β G F := by
  rw [coupled, coupled, integral_prod_symm _ (integrable_coupled T β hf hg),
    integral_prod _ (integrable_coupled T β hg hf)]
  refine integral_congr_ae (.of_forall fun w => integral_congr_ae (.of_forall fun z => ?_))
  have he : seam T β (z,w) = seam T β (w,z) := by
    unfold seam
    refine congrArg (β * ·) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [XY.real_div, mul_comm]
  dsimp only
  rw [he, mul_comm (F z)]

omit [DecidableEq I] in
theorem coupled_neg (T : Finset I) (β : ℝ) (hf : Continuous F) (hg : Continuous G) :
    coupled T β (fun z => F (-z)) (fun z => G (-z)) = coupled T β F G := by
  erw [coupled, coupled, integral_prod _
    (integrable_coupled T β (hf.comp continuous_neg) (hg.comp continuous_neg)),
    integral_prod _ (integrable_coupled T β hf hg)]
  conv_rhs => rw [← change_sign]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  conv_rhs => rw [← change_sign]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp [seam, div_eq_mul_inv]

omit [DecidableEq I] in
theorem coupled_linear (T : Finset I) (β a b : ℝ) (hf : Continuous F)
    (hg : Continuous G) (hw : Continuous W) :
    coupled T β (fun z => a * F z + b * G z) W =
      a * coupled T β F W + b * coupled T β G W := by
  have hi := (integrable_coupled T β hf hw).const_mul a
  have hj := (integrable_coupled T β hg hw).const_mul b
  rw [coupled, coupled, coupled, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi hj]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem deviation_left (S T : Finset I) (β : ℝ) (hw : Continuous W) (hf : Continuous F) :
    coupled T β (deviation S W) F =
      (coupled T β (pinnedWeight S W) F + coupled T β (fun z => pinnedWeight S W (-z)) F)/2 -
        marginal S W 1 * coupled T β W F := by
  let P := pinnedWeight S W
  let A (z) := (1/2 : ℝ) * P z + 1/2 * P (-z)
  have hp : Continuous P := continuous_pinnedWeight S hw
  have ha : Continuous A := (hp.const_mul _).add ((hp.comp continuous_neg).const_mul _)
  have he : deviation S W = fun z => 1 * A z + (-marginal S W 1) * W z := by
    funext z
    unfold A P deviation
    ring
  rw [he, coupled_linear T β _ _ ha hw hf, one_mul]
  unfold A
  have hn : Continuous (fun z => P (-z)) := hp.comp continuous_neg
  rw [coupled_linear T β _ _ hp hn hf]
  unfold P
  ring

theorem deviation_square (S T : Finset I) (β : ℝ)
    (hw : Continuous W) (he : ∀ z, W (-z) = W z) :
    let P := pinnedWeight S W
    let m := marginal S W 1
    coupled T β (deviation S W) (deviation S W) =
      (coupled T β P P + coupled T β P (fun z => P (-z)))/2 -
      2*m*coupled T β P W + m^2*coupled T β W W := by
  intro P m
  let H := deviation S W
  let Q := fun z => P (-z)
  have hp : Continuous P := continuous_pinnedWeight S hw
  have hq : Continuous Q := hp.comp continuous_neg
  have hh : Continuous H := continuous_deviation S hw
  have hd : (fun z => H (-z)) = H := by
    funext z
    simp only [H, deviation, neg_neg, he, add_comm]
  have h₁ : coupled T β Q H = coupled T β P H := by
    simpa only [hd] using coupled_neg T β hp hh
  have h₂ : coupled T β Q W = coupled T β P W := by
    simpa only [he] using coupled_neg T β hp hw
  have h₃ := deviation_left S T β hw hh
  have h₄ := deviation_left S T β hw hp
  have h₅ := deviation_left S T β hw hw
  change coupled T β H H = _
  erw [h₃, h₁, coupled_swap T β hp hh, h₄, coupled_swap T β hw hh, h₅, h₂,
    coupled_swap T β hq hp, coupled_swap T β hw hp]
  unfold m Q P
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
