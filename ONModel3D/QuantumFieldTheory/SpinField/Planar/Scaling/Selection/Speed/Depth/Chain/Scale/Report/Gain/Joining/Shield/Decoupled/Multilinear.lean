module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.External
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! The marked series is multilinear in the remaining real graph measures, including a tuple with no entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Physical.TreeLaw (gross)

variable {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hx : ∀ j y, A j y ∈ grade D.used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖A j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2)

def multilinear (T : Reading W) (θ : Wide) (A : ℕ → ContinuousMultilinearMap ℝ E (N W))
    (t : ℝ) (m : ℕ) (hs : ∀ y, Summable (values T θ A t m y)) :
    MultilinearMap (RingHom.id ℝ) E ℝ where
  toFun y := ∑' p, values T θ A t m y p
  map_update_add' y i x z := by
    rw [← (hs _).tsum_add (hs _)]
    refine tsum_congr fun q => ?_
    simp only [values,diagonals,ContinuousMultilinearMap.map_update_add,
      map_add,_root_.add_apply,mul_add]
  map_update_smul' y i c x := by
    rw [RingHom.id_apply,smul_eq_mul,← tsum_mul_left]
    refine tsum_congr fun q => ?_
    simp only [values,diagonals,ContinuousMultilinearMap.map_update_smul,
      map_smul,_root_.smul_apply,smul_eq_mul]
    ring

theorem unit_estimate {f : MultilinearMap (RingHom.id ℝ) E ℝ} {M : ℝ}
    (h : ∀ y : ∀ i, E i, (∀ i, ‖y i‖ ≤ 1) → ‖f y‖ ≤ M) (y : ∀ i, E i) :
    ‖f y‖ ≤ M * ∏ i, ‖y i‖ := by
  let z := fun i => ‖y i‖⁻¹ • y i
  have hz (i) : ‖z i‖ ≤ 1 := by
    by_cases hi : y i = 0
    · simp [z,hi]
    dsimp only [z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  have hy : (fun i => ‖y i‖ • z i) = y := by
    funext i
    by_cases hi : y i = 0
    · simp [hi]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hi) _
  have hh := f.map_smul_univ (fun i => ‖y i‖) z
  rw [hy] at hh
  rw [hh]
  change ‖(∏ i, ‖y i‖) • f z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (h z hz) (by positivity)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
