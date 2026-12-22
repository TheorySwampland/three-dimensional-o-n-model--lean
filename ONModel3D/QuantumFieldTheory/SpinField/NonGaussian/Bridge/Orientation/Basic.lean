module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Monomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! For a fixed list of numbered bonds, the product of their cosines
averages over the two directions of every copy. Haar integration keeps
exactly the directions that balance the external character. See
`switch/identity.md`, equations (1) and (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

/-- Fraction of the orientations of the labelled bond copies in `l` that
cancel `p`. Repeated vertices and repeated bonds are allowed. -/
def orient [Fintype I] (l : List (I × I)) (p : Charge I) : ℝ :=
  ∫ z, re (p z) * (l.map fun e => re (z e.1 / z e.2)).prod ∂product I

theorem continuous_orient_product (l : List (I × I)) :
    Continuous fun z : I → Circle => (l.map fun e => re (z e.1 / z e.2)).prod := by
  induction l with
  | nil => exact continuous_const
  | cons e l ih =>
    exact (continuous_re.comp ((continuous_apply e.1).div' (continuous_apply e.2))).mul ih

variable [Fintype I]

theorem orient_nil (p : Charge I) [Decidable (p = 1)] :
    orient [] p = if p = 1 then 1 else 0 := by
  have hi := (Current.complexTest p).continuous.integrable_of_hasCompactSupport
    (μ := product I) (.of_compactSpace _)
  simp only [orient,List.map_nil,List.prod_nil,mul_one]
  change (∫ z, RCLike.re (Current.complexTest p z) ∂product I) = _
  rw [integral_re hi,Current.orthogonality]
  split <;> simp

theorem orient_inv (l : List (I × I)) (p : Charge I) : orient l p⁻¹ = orient l p := by
  unfold orient
  apply integral_congr_ae
  filter_upwards with z
  change re (p z)⁻¹ * _ = _
  simp [re]

theorem orient_cons (l : List (I × I)) (p : Charge I) (u v : I) :
    2 * orient ((u,v)::l) p = orient l (p * (evaluation u / evaluation v)) +
      orient l (p * (evaluation v / evaluation u)) := by
  have hi (q : Charge I) : Integrable (fun z =>
      re (q z) * (l.map fun e => re (z e.1 / z e.2)).prod) (product I) :=
    ((continuous_re.comp (map_continuous q)).mul (continuous_orient_product l)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [orient,orient,orient,← integral_const_mul,← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [List.map_cons,List.prod_cons]
  change 2 * (re (p z) * (re (z u / z v) * _)) =
    re (p z * (z u / z v)) * _ + re (p z * (z v / z u)) * _
  rw [← inv_div (z u) (z v),← div_eq_mul_inv,real_mul,real_div (p z)]
  ring

theorem orient_nonneg (l : List (I × I)) (p : Charge I) : 0 ≤ orient l p := by
  classical
  induction l generalizing p with
  | nil => rw [orient_nil]; split <;> simp
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    exact nonneg_of_mul_nonneg_right
      ((add_nonneg (ih _) (ih _)).trans_eq (orient_cons l p u v).symm) zero_lt_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
