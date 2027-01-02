module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Equator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A circle of possible common poles lies on the equator. Even when the initially chosen pole is obstructed, the circle contains a point at the prescribed distance from the obstructing centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Spherical
open WithLp Matrix
open Real (sin cos)
open scoped Classical

def turn (t : ℝ) : Atlas.Space := toLp 2 ![cos t,sin t,0,0]

theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp [turn]

theorem plane (t : ℝ) : turn t 3 = 0 := rfl

theorem continuous_turn : Continuous turn := by
  unfold turn
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const
  exact continuous_const

theorem end_dist : dist (-(turn 0)) (-(turn Real.pi)) = 2 := by
  have he : turn Real.pi = -turn 0 := by
    ext i
    fin_cases i <;> simp [turn]
  rw [dist_neg_neg,he,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ (turn 0),
    norm_smul,norm_turn,Real.norm_of_nonneg zero_le_two,mul_one]

theorem escape (x : Atlas.Space) {d : ℝ} (hd : d ≤ 1)
    (hx : dist x (-(turn 0)) < d) :
    ∃ t : ℝ, 3*d/4 ≤ dist x (-(turn t)) ∧ dist x (-(turn t)) ≤ d := by
  by_cases h : 3*d/4 ≤ dist x (-(turn 0))
  · exact ⟨0,h,hx.le⟩
  let f := fun t => dist x (-(turn t))
  have hf : Continuous f := continuous_const.dist continuous_turn.neg
  have hi : 3*d/4 ≤ f Real.pi := by
    unfold f
    have ht := dist_triangle_left (-(turn 0)) (-(turn Real.pi)) x
    rw [end_dist] at ht
    linarith only [hd,hx,ht]
  obtain ⟨t,_,he⟩ := intermediate_value_Icc Real.pi_pos.le hf.continuousOn
    (show 3*d/4 ∈ Set.Icc (f 0) (f Real.pi) from ⟨(lt_of_not_ge h).le,hi⟩)
  exact ⟨t,he.ge,he.le.trans (by linarith only [dist_nonneg.trans_lt hx])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
