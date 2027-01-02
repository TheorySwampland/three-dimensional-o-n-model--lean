module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Direction
import Mathlib.Tactic.Linarith

/-! Remove one fixed growth allowance from every coefficient of a subexponential row. The allowance commutes with both evaluation and differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type*} [NormedAddCommGroup X]

open Selection.Path.Secant (derivative derivative_jet)

variable [NormedSpace ℝ X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : Family σ X Y}

def weighted (a : σ → ℝ) (P : Family σ X Y) : Family σ X Y :=
  fun u n => a u • P u n

theorem weighted_jet (a : σ → ℝ) (P : Family σ X Y) (m : ℕ) (x : σ → X) (u : σ) :
    jet (weighted a P) m x u = a u • jet P m x u := by
  simp only [jet_eq_sum,weighted,term,_root_.smul_apply,smul_sum]

theorem weighted_deriv (a : σ → ℝ) (P : Family σ X Y) (m : ℕ) (x : σ → X) (u : σ) (v : X) :
    jet (derivative (weighted a P)) m x u v = a u • jet (derivative P) m x u v := by
  rw [derivative_jet,derivative_jet]
  simp only [weighted,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.changeOriginSeries,
    _root_.sum_apply,FormalMultilinearSeries.changeOriginSeriesTerm_apply,_root_.smul_apply,smul_sum]

theorem slow_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ha : PositiveScale f a) {g : σ → V} (hg : Slow f (radius a) g) :
    (fun u => a u • g u) =O[f] fun _ => (1:ℝ) := by
  refine ((scale_rate ha).smul (hg 1 one_pos)).trans ?_
  refine IsBigO.of_bound (exp 1) ?_
  filter_upwards [ha.large] with s hs
  rw [smul_eq_mul,norm_one,mul_one,
    Real.norm_of_nonneg (mul_nonneg (rate_pos ..).le (rate_pos ..).le),
    rate,rate,← Real.exp_add,Real.exp_le_exp,window_radius]
  linarith only [hs]

theorem weighted_bound (ha : PositiveScale f a) (hP : Controlled f (radius a) P) :
    BoundedCoeff f (weighted a P) := fun n => slow_bound ha (hP n)

theorem scaled_cut (ha : PositiveScale f a) {y : σ → Y} {N : ℕ}
    (h : (fun u => a u • y u) =O[f] fun u => a u ^ (N+1)) :
    y =O[f] fun u => a u ^ N := by
  obtain ⟨C,_,hC⟩ := h.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [ha.pos,hC.bound] with s hs he
  rw [norm_smul,pow_succ',norm_mul] at he
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hs.ne')
  exact he.trans_eq (mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
