module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Bin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A rotation across sibling angular intervals. On the half where
it is used the rotation alters exactly one digit and stays inside the
chosen angular chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Angle

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram

def turn (t : ℝ) := rotateSpin (XY.spinMul (Circle.exp (-(2*π*t))))

variable {x : Spin 2} {k : ℕ} {t : ℝ}

theorem unit (x : Spin 2) : coordinate x ∈ Ico (0:ℝ) 1 := by
  rw [coordinate,mem_Ico,div_lt_one (by positivity : 0 < 2*π)]
  exact ⟨div_nonneg (sub_nonneg.mpr (Complex.arg_le_pi _)) (by positivity),
    by linarith only [Complex.neg_pi_lt_arg (XY.point x : ℂ)]⟩

theorem arg_eq (x : Spin 2) : Complex.arg (XY.point x : ℂ) = π-2*π*coordinate x := by
  rw [coordinate,mul_div_cancel₀ _ (by positivity),sub_sub_cancel]

theorem recover (x : Spin 2) : Circle.exp (π-2*π*coordinate x) = XY.point x := by
  rw [← arg_eq,Circle.exp_arg]

theorem coordinate_turn (h : coordinate x+t ∈ Ico (0:ℝ) 1) :
    coordinate (turn t x) = coordinate x+t := by
  have he : XY.point (turn t x) = Circle.exp (π-2*π*(coordinate x+t)) := by
    rw [turn,XY.point_rotate,← recover x,← Circle.exp_add]
    congr 1
    ring
  have hl : -π < π-2*π*(coordinate x+t) := by
    linarith only [mul_lt_mul_of_pos_left h.2 pi_pos]
  have hu : π-2*π*(coordinate x+t) ≤ π := sub_le_self _ (mul_nonneg (by positivity) h.1)
  rw [coordinate,he,Circle.arg_exp hl hu,sub_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]

theorem preserved (t : ℝ) :
    MeasurePreserving (turn t) (sphereLaw 2) (sphereLaw 2) :=
  rotateSpin_measurePreserving _

theorem norm_sub (x : Spin 2) (t : ℝ) :
    ‖(turn t x).val-x.val‖ ≤ 2*π*|t| := by
  rw [← XY.complexCoord.norm_map,map_sub]
  change ‖(XY.point (turn t x):ℂ) - XY.point x‖ ≤ _
  rw [turn,XY.point_rotate,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,
    mul_one,Circle.coe_exp,mul_comm (↑(-(2*π*t):ℝ):ℂ)]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(2*π*t))).trans_eq (by
    rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π)])

theorem raise (h : digit k x = false) :
    digit k (turn (step k) x) = true ∧
      ∀ j ≠ k, digit j (turn (step k) x) = digit j x := by
  have he := coordinate_turn (above (unit x) (show bit k (coordinate x) = false from h))
  refine ⟨?_,?_⟩
  · change bit k (coordinate (turn (step k) x)) = true
    rw [he]
    exact (exchange (unit x).1 h).1
  intro j hj
  change bit j (coordinate (turn (step k) x)) = _
  rw [he]
  exact (exchange (unit x).1 h).2 j hj

theorem lower (h : digit k x = true) :
    digit k (turn (-step k) x) = false ∧
      ∀ j ≠ k, digit j (turn (-step k) x) = digit j x := by
  obtain ⟨hm,hh⟩ := below (unit x) (show bit k (coordinate x) = true from h)
  have he : coordinate (turn (-step k) x) = coordinate x-step k :=
    coordinate_turn (t := -step k) hm
  refine ⟨?_,?_⟩
  · change bit k (coordinate (turn (-step k) x)) = false
    rwa [he]
  intro j hj
  change bit j (coordinate (turn (-step k) x)) = bit j (coordinate x)
  rw [he,← (exchange hm.1 hh).2 j hj,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Angle
end
