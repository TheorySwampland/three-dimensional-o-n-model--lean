module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Sum
import Mathlib.Tactic.Positivity

/-! The three operations for a single child use one common scale.
The receiving cell and the source node are fixed before taking
the operator norms. -/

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

structure Link (M : Model F) (K τ : ℝ) (t : Spacing) (n b m : ℕ) : Prop where
  ready : Ready M K t
  size : K = 4*M.radius
  geometry : Arm.Geometry M K
  price : Arm.Conditions M τ
  scale : Mesh M K n
  steps : (b:ℝ) = F.ratio.val^(m+1)
  pos : 0 < b

namespace Link

variable (h : Link M K τ t n b m) (x : Cell (n*b))

def climb : N Graph →L[ℝ] N Graph :=
  Arm.direct (u := Cell.center) (q := Cell.center) (x := x) (y := Cell.parent h.pos x)
    h.price (Arm.cells h.geometry h.scale.lattice h.scale.pos h.scale.radius h.steps h.pos x)

theorem climb_bound :
    ‖h.climb x‖ ≤ Arm.budget M τ 0 * (τ⁻¹)^(m+1) :=
  Arm.direct_bound ..

include h in
theorem close : dist x.center (Cell.parent h.pos x).center ≤ 2*(1/(n:ℝ)) := by
  rw [← div_eq_mul_one_div]
  exact Cell.parent_dist h.pos x

variable [Fintype κ]

def emit (δ : ℝ) : ℕ → (κ → ℝ) →L[ℝ] N Graph :=
  write (u := Cell.center) (q := Cell.center) (x := x) (y := Cell.parent h.pos x)
    h.ready (h.scale.unit h.geometry) (Anchor.cell x) h.geometry h.price h.scale.radius
    (h.close x) (factor F t δ)

theorem emit_bound (hδ : 0 ≤ δ) (hd : δ ≤ 2) :
    ∑ j ∈ range m, ‖h.emit x δ j‖ ≤ allowance M τ t K (unitCost F t) := by
  have hu : 0 ≤ unitCost F t := by
    exact sum_nonneg fun i _ => pow_nonneg (zero_le_one.trans (le_max_left ..)) _
  exact sum_le _ _ _ _ _ _ _ _ hu (factor_bound F t hδ hd) m

variable (o : Station M Cell.center x H)

def scan (δ : ℝ) : N Graph →L[ℝ] Slot.Line (κ → ℝ) :=
  stream h.ready h.size (Anchor.cell x) o (h.scale.rod h.geometry h.steps h.pos)
    (h.scale.guard h.steps h.pos) (h.scale.small h.steps h.pos) h.price δ

theorem scan_bound (hδ : 0 ≤ δ) (hd : δ ≤ 2) :
    ‖h.scan x o δ‖ ≤ ceiling M K H t * ∑' j, Arm.budget M τ j :=
  stream_cost _ _ _ _ _ _ _ _ hδ hd

theorem causal (δ : ℝ) (g : N Graph) (i : ℤ) (hi : i ≤ 0) :
    h.scan x o δ g i = 0 :=
  stream_past _ _ _ _ _ _ _ _ δ g i hi

end Link

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
