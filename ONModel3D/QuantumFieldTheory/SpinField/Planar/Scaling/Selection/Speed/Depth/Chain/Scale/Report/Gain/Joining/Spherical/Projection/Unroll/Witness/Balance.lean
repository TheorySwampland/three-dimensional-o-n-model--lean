module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Witness.Endpoint

/-! All sampled rows vanish by induction, since only earlier emissions enter a row. -/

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

open Letter.Period.Magnetic.Initial (Tested)

variable (he : F.ends = book.ends) (ha : 64*M.guard ≤ F.ratio.val)
    (hq : q.read = fun g => g.value (Anchor.cell x).pole book p.L p.D F)
    {y : N Graph} (hy : Silent M p x y)

include he ha hq hy in
theorem zero (j : ℕ) (hj : j ≤ m) : sampled h x q p.δ j y = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have ht (r : Fin F.ends.count) :=
      hy.vanish (outer h x r j) (Patch.tuned z₀ h.ready.tiny (tuned h _))
        (fun _ => rfl) (packed h x r hj) (initial h x r hj)
    choose L hL h₀ using ht
    funext k
    let A (r : Fin F.ends.count) := F.ends.left k r * Patch.correction F t p.δ r
    let f (r : Fin F.ends.count) (z : N Graph) := A r *
      (N.eval _ z (L r) - correction h p x q (outer h x r j) j z)
    have hf : Tested (fun z => ∑ r, f r z) := by
      refine Tested.sum _ (P := f) fun r => ?_
      have ht : Tested (fun z : N Graph => N.eval _ z (L r)) := ⟨L r,fun _ => rfl⟩
      exact (ht.sub (test h p x q (outer h x r j) hj)).mul _
    have hv : sampled h x q p.δ j y k = ∑ r, f r y := by
      refine hy.support.exchange M ε (sampled_test h x q p.δ hj k) hf fun g hg => ?_
      have hs : sampled h x q p.δ j (M.raw ε g) = Raw.row h p z₀ 0 j g :=
        Raw.scan h p x q hq ⟨g,hg⟩ j hj
      rw [hs,Raw.row,Nat.zero_add]
      refine sum_congr rfl fun r _ => ?_
      dsimp only [f]
      rw [hL r g hg]
      exact congrArg (A r * ·) (telescope h p x q r he ha hq hj ⟨g,hg⟩).symm
    rw [hv]
    refine sum_eq_zero fun r _ => ?_
    have ho : correction h p x q (outer h x r j) j y = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [ih i hi' (hi'.le.trans hj),map_zero,map_zero]
    dsimp only [f]
    rw [h₀ r,ho,sub_zero,mul_zero]

end Unroll.Witness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
