module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Collect
import Mathlib.Tactic.Positivity

/-! Change the cutoff of each incoming factor separately, avoiding
any connectedness assumption on their union. The uncovered graph
is still in its original coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Atlas Pressure.Geometry

namespace Model

variable {M : Model F} {t : Finset (Cell (n*b))} {y : Finset (Cell n)}
    {hh : 0 ≤ H} {γ : ℝ}

variable (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b)
    (ht : (contact (n*b) H hh).Connected t) (hH : 16 ≤ H) (hL : H ≤ 3*M.radius)

def tariff (M : Model F) (H : ℝ) (b : ℕ) (t : Finset (Cell (n*b))) :=
  (b:ℝ)^M.exponent * exp (M.toll H*t.card)

def bundle : N Graph →L[ℝ] N Graph :=
  (M.forget Cell.center (1/(n:ℝ)) (t.image (Cell.parent hb))).comp
    ((assign (hb := hb) (y := t.image (Cell.parent hb)) (Or.inl rfl) hn hb' ht hH hL).comp
      (M.restrict Cell.center (1/((n*b:ℕ):ℝ)) t))

theorem bundle_bound : ‖bundle hn hb' hb ht hH hL‖ ≤ M.tariff H b t := by
  unfold bundle
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (M.forget_bound _ _ _)).trans ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (M.restrict_bound _ _ _)).trans
      (assign_bound ..))

theorem bundle_raw (g : Graph) (hg : M.Valid Cell.center (1/((n*b:ℕ):ℝ)) t g) :
    bundle hn hb' hb ht hH hL (M.raw (1/((n*b:ℕ):ℝ)) g) = M.raw (1/(n:ℝ)) g := by
  rw [bundle,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    M.restrict_raw _ _ _ ⟨g,hg⟩]
  erw [assign_atom,forget_atom]

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
