module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Front
import Mathlib.Tactic.Ring

/-! Write the actual unnormalized output and evaluate it in a fixed test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw

open Filter Finset Real
open scoped Topology Classical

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
    (p : Grade.Raw l book η C A Δ) (z : Anchor v) (O : Graph)

def written (i j : ℕ) (y : κ → ℝ) :=
  ∑ k, y k • ∑ r, (F.ends.right k r * Patch.factor F t p.δ r) •
    M.raw σ (current h z (i+1) j (seed h z i r))

theorem write_normal (x : Cell (n*b)) (i j : ℕ) (hij : i+1+j=m) (y : κ → ℝ) :
    (τ⁻¹)^(j+1) • h.emit x p.δ j y =
      written h p (Anchor.cell x) i j y := by
  rw [Patch.Link.emit,Patch.write_value,earlier h hij,start h hij,written]
  rw [Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_comm ((τ⁻¹)^_) (y k),Finset.smul_sum]
  refine congrArg (y k • ·) (sum_congr rfl fun r _ => ?_)
  rw [smul_comm ((τ⁻¹)^_) (F.ends.right k r),
    smul_comm ((τ⁻¹)^_) (Patch.factor F t p.δ r),smul_smul ((τ⁻¹)^_) (τ^_),← mul_pow,
    inv_mul_cancel₀ h.price.pos.ne',one_pow,one_smul,mul_smul (F.ends.right k r)]
  rfl

theorem written_read {L : N Graph →ₗ[ℝ] ℝ} {i j : ℕ}
    (hl : ∀ r : Fin F.ends.count,
      L (M.raw σ (current h z (i+1) j (seed h z i r))) =
        value h p z O (i+1) j (seed h z i r)) (y : κ → ℝ) :
    L (written h p z i j y) = front h p z O i j y := by
  simp only [written,map_sum,map_smul,hl,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw
end
