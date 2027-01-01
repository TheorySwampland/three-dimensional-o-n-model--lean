module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Station
import Mathlib.Tactic.Positivity

/-! The actual exterior measurements, including the graph unit
correction, supply a single causal stream with a uniform operator
norm. Each coefficient uses exactly the indicated number of marks. -/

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

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable [Fintype κ] {u : I → Space} {x : I} {H τ : ℝ}
    (h : Ready M K t) (hk : K = 4*M.radius)
    (z : Anchor (u x)) (o : Station M u x H) (d : Arm.Rod M K s n)
    (hh : M.guard*(M.radius*(32*(F.ratio.val^n*s))) ≤ 1/8)
    (hs : K*(F.ratio.val^n*s) ≤ 1/4)
    (c : Arm.Conditions M τ)

def scan (δ : ℝ) (i : Fin n) :=
  matrix h hk (d.unitAt i hs) z (o.atLevel d hh i) δ

def stream (δ : ℝ) : N Graph →L[ℝ] Slot.Line (κ → ℝ) :=
  d.stream z c (scan h hk z o d hh hs δ)

theorem stream_cost (hδ : 0 ≤ δ) (hd : δ ≤ 2) :
    ‖stream h hk z o d hh hs c δ‖ ≤ ceiling M K H t * ∑' j, Arm.budget M τ j :=
  d.charge z c _ (ceiling_nonneg M K t o.nonneg)
    (fun i => matrix_bound h hk (d.unitAt i hs) z (o.atLevel d hh i) hδ hd)

theorem stream_past (δ : ℝ) (v : N Graph) (j : ℤ) (hj : j ≤ 0) :
    stream h hk z o d hh hs c δ v j = 0 :=
  d.past z c _ _ _ hj

theorem stream_atom (δ : ℝ) (y : M.Label u s {x}) (i : Fin n) (k : κ) :
    stream h hk z o d hh hs c δ (M.raw s y.val) ((i.val:ℤ)+1) k =
      τ^(i.val+1) * ∑ j, (F.ends.left k j * correction F t δ j) *
        o.read (joint (d.spacing i) t z j
          (Arm.target (q := u) (y := x) (d.stage z i) y)) := by
  rw [stream,Arm.Rod.at_label,Pi.smul_apply,smul_eq_mul,scan,matrix_atom]
  rfl

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
