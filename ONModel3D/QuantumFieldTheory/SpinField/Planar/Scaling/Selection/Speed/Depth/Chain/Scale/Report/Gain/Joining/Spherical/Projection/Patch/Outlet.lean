module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link
import Mathlib.Tactic.Positivity

/-! Each level stores one causal source map per cell. At the
outermost level no further low coordinate is required, so zero
maps are sufficient there. -/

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
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


open Atlas (Cell)

variable {m : ℕ} {τ H : ℝ}

variable [Fintype κ]

def capCost (M : Model F) (K τ H : ℝ) (t : Spacing) :=
  ceiling M K H t * ∑' j, Arm.budget M τ j

structure Outlet (M : Model F) (K τ H : ℝ) (t : Spacing) (n : ℕ) where
  read : Cell n → N Graph →L[ℝ] Slot.Line (κ → ℝ)
  bound : ∀ x, ‖read x‖ ≤ capCost M K τ H t
  past : ∀ x y j, j ≤ (0:ℤ) → read x y j = 0

def terminal (M : Model F) (K τ H : ℝ) (t : Spacing) (n : ℕ)
    (hp : 0 < τ) (hh : 0 ≤ H) : Outlet M K τ H t n where
  read _ := 0
  bound _ := by
    rw [norm_zero]
    exact mul_nonneg (ceiling_nonneg M K t hh)
      (tsum_nonneg fun j => (Arm.budget_pos M hp j).le)
  past _ _ _ _ := rfl

namespace Link

variable (h : Link M K τ t n b m) (o : ∀ x : Cell (n*b), Station M Cell.center x H)

def outlet (hδ : 0 ≤ δ) (hd : δ ≤ 2) : Outlet M K τ H t (n*b) where
  read x := h.scan x (o x) δ
  bound x := h.scan_bound x (o x) hδ hd
  past x := h.causal x (o x) δ

end Link

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
