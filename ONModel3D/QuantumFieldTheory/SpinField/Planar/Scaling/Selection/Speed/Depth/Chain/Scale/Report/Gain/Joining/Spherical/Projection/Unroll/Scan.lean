module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Rod
import Mathlib.Tactic.Positivity

/-! Identify the causal scan of a single registered diagram with
its measured exterior rows. The compensation cancels before
applying the measured inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow
open Critical (Spacing)
open Mixed (Graph)
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Atlas.Space}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "δ" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Network.Flow.Mark (Book)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {C A Δ : ℝ}
    (p : Grade.Sample l book η C A Δ) (z : Anchor v) (O : Graph)

variable (x : Cell (n*b)) {H : ℝ} (q : Patch.Station M Cell.center x H)

omit [Fintype κ] in
theorem climb (g : M.Label Cell.center δ {x}) :
    h.climb x (M.raw δ g.val) = M.raw σ (current h (Anchor.cell x) 0 m g.val) := by
  rw [Patch.Link.climb,Arm.direct_raw h.price _ g,current,← stage h]
  rfl

omit [Fintype κ] in
theorem same_pitch (i : Fin (m+1)) :
    (h.scale.rod h.geometry h.steps h.pos).spacing i = pitch h (i.val+1) := rfl

theorem scan (hq : q.read = fun g => g.value (Anchor.cell x).pole book p.L p.D F)
    (g : M.Label Cell.center δ {x}) (i : ℕ) (hi : i ≤ m) :
    (τ⁻¹)^(i+1) • h.scan x q p.δ (M.raw δ g.val) (↑i+1) =
      row h p (Anchor.cell x) 0 i g.val := by
  let r : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  funext k
  rw [Pi.smul_apply,Patch.Link.scan,Patch.stream_atom _ _ _ _ _ _ _ _ _ g r k,
    smul_eq_mul,← mul_assoc]
  change (τ⁻¹)^(i+1)*τ^(i+1) * _ = _
  rw [← mul_pow,inv_mul_cancel₀ h.price.pos.ne',one_pow,one_mul,same_pitch,hq,row,Nat.zero_add,
    current,← stage h]
  rfl

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
