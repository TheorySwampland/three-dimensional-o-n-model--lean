module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Witness.Balance

/-! Recover the entire finite signal from its vanishing sampled rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll.Witness

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Pressure.Convolution (Carried)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)

local notation "z₀" => Anchor.cell x

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem scan (he : F.ends = book.ends) (ha : 64*M.guard ≤ F.ratio.val)
    (hq : q.read = fun g => g.value (Anchor.cell x).pole book p.L p.D F)
    {y : N Graph} (hy : Silent M p x y) : h.scan x q p.δ y = 0 := by
  let d := h.scale.rod h.geometry h.steps h.pos
  let Y := Patch.scan h.ready h.size (Anchor.cell x) q d
    (h.scale.guard h.steps h.pos) (h.scale.small h.steps h.pos) p.δ
  let A := d.input (Anchor.cell x) h.price Y
  have hA (i : Fin (m+1)) : A i y = 0 := by
    have ht := zero h p x q he ha hq hy i.val (Nat.le_of_lt_succ i.isLt)
    rw [sampled_apply] at ht
    have hv : h.scan x q p.δ y ((i.val:ℤ)+1) = A i y := Arm.readings_at _ y i
    rw [hv] at ht
    exact (smul_eq_zero.mp ht).resolve_left (pow_pos (inv_pos.mpr h.price.pos) _).ne'
  change Arm.readings A y = 0
  rw [Arm.readings,_root_.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  apply BoundedContinuousFunction.ext
  intro k
  change Arm.entry i.val (A i) y k = 0
  rw [Arm.entry_apply,hA,ite_self]

end Unroll.Witness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
