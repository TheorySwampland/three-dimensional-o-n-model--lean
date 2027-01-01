module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Under a single nonsingleton registration the representative on
the parent support has exactly the same mixed graph. The complete
input and output factors are retained in the norm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Registration Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas Pressure.Geometry

variable {κ : Type} {F : Frame κ} {M : Model F} {H : ℝ} {n b : ℕ}
    {t : Finset (Cell (n*b))} {y : Finset (Cell n)}
    {hh : 0 ≤ H} {hb : 0 < b}

variable (h : Route hb t y) (hn : 0 < n) (hb' : 4 ≤ b)
    (ht : (contact (n*b) H hh).Connected t) (hH : 16 ≤ H) (hL : H ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

def assign : Common E →L[ℝ] Common E :=
  (packet M Cell.center (1/(n:ℝ)) y S P).comp
    ((Model.assign h hn hb' ht hH hL).comp (extract M Cell.center (1/((n*b:ℕ):ℝ)) t))

theorem assign_cost :
    ‖assign h hn hb' ht hH hL S P‖ ≤
      (1+‖S‖*‖P‖) * (‖Model.assign h hn hb' ht hH hL‖ * 2) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (packet_bound ..)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (extract_bound ..) (norm_nonneg _)))
    (norm_nonneg _) (by positivity))

theorem assign_read (x : M.Label Cell.center (1/((n*b:ℕ):ℝ)) t)
    (w : Common E) (hw : total w = M.raw (1/((n*b:ℕ):ℝ)) x.val) :
    total (assign h hn hb' ht hH hL S P w) = M.raw (1/(n:ℝ)) x.val := by
  rw [assign,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,extract,
    ContinuousLinearMap.comp_apply,hw,M.restrict_raw _ _ _ x,Model.assign_atom,packet_atom]

theorem assign_bound {p k D : ℝ} (w : Common E)
    (he : Price.weight b p (4*k) y.card * ‖Model.assign h hn hb' ht hH hL‖ ≤
      D*Price.weight b p (4*k) t.card) :
    ‖Price.weight b p (4*k) y.card •
      scale b p k t.card (assign h hn hb' ht hH hL S P) w‖ ≤
      ((1+‖S‖*‖P‖)*2*D)*‖w‖ := by
  refine transport (by exact_mod_cast hb) _ _ _ ?_
  refine (mul_le_mul_of_nonneg_left (assign_cost h hn hb' ht hH hL S P)
    (positive (by exact_mod_cast hb : (1:ℝ) ≤ b) _ _ _).le).trans ?_
  rw [mul_assoc ((1+‖S‖*‖P‖)*2) D]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
  ring

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
