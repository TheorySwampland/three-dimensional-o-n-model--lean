module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Gather
import Mathlib.Tactic.Positivity

/-! Collect compatible child supports in the physical coordinates of
the common carrier. Its output consists of mixed graphs alone. -/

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

variable {κ J : Type} {F : Frame κ} {M : Model F} {s H : ℝ} {n b : ℕ}
    [Fintype J] [Nonempty J] {t : J → Finset (Cell (n*b))} {y : Finset (Cell n)}
    {hh : 0 ≤ H}

variable (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b)
    (ht : ∀ j, (contact (n*b) H hh).Connected (t j)) (hH : 16 ≤ H) (hL : H ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)

def assemble (y : Finset (Cell n)) :
    ContinuousMultilinearMap ℝ (fun _ : J => Common E) (Common E) :=
  (packet M Cell.center (1/(n:ℝ)) y S P).compContinuousMultilinearMap
    ((Model.gather hn hb' hb ht hH hL y).compContinuousLinearMap (fun _ => total))

theorem assemble_bound :
    ‖assemble hn hb' hb ht hH hL S P y‖ ≤
      (1+‖S‖*‖P‖) * ((∏ j, M.tariff H b (t j)) * 2^Fintype.card J) := by
  unfold assemble
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul (packet_bound ..) ?_ (norm_nonneg _) (by positivity))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul (Model.gather_bound ..) ?_ (prod_nonneg fun _ _ => norm_nonneg _)
      ((norm_nonneg _).trans (Model.gather_bound (y := y) hn hb' hb ht hH hL)))
  rw [prod_const,card_univ]
  exact pow_le_pow_left₀ (norm_nonneg _) total_norm _

variable (ha : M.Apart Cell.center (1/((n*b:ℕ):ℝ)) t)
    (hy : ∀ j, (t j).image (Cell.parent hb) ⊆ y)
    (g : J → Graph) (hg : ∀ j, M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (t j) (g j))

include ha hy hg in
theorem assemble_raw (x : J → Common E)
    (hx : ∀ j, total (x j) = M.raw (1/((n*b:ℕ):ℝ)) (g j)) :
    total (assemble hn hb' hb ht hH hL S P y x) = M.raw (1/(n:ℝ)) (pool g) := by
  change total (packet M Cell.center (1/(n:ℝ)) y S P
    (Model.gather hn hb' hb ht hH hL y (fun j => total (x j)))) = _
  simp only [hx]
  rw [Model.gather_raw hn hb' hb ht hH hL ha hy g hg,packet_atom]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
