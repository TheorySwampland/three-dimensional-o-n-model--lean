module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At each index of the renewal, place a template at the corresponding
smaller unit and add the missing spherical chain. -/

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


def subscale (F : Frame κ) (r : ℝ) (n : ℕ) := r/F.ratio.val^(n+1)

theorem subscale_pos (F : Frame κ) (hr : 0 < r) (n : ℕ) : 0 < subscale F r n :=
  div_pos hr (pow_pos F.ratio.property _)

theorem subscale_eq (F : Frame κ) (r : ℝ) (n : ℕ) :
    r = F.ratio.val^(n+1)*subscale F r n := by
  exact (mul_div_cancel₀ r (pow_pos F.ratio.property _).ne').symm

variable (e : UnitAt F K r ρ) (n)

def earlier (F : Frame κ) (ρ : Spacing) (n : ℕ) : Spacing :=
  ⟨ρ.val/F.ratio.val^(n+1),div_pos ρ.property (pow_pos F.ratio.property _)⟩

include e in
theorem start : UnitAt F K (subscale F r n) (earlier F ρ n) := by
  refine ⟨subscale_pos F e.scale n,?_,?_,?_⟩
  · change ρ.val/F.ratio.val^(n+1) = _
    rw [e.eq,subscale,mul_div_assoc]
  · obtain ⟨j,hj⟩ := e.lattice
    refine ⟨j-((F.long*(n+1):ℕ):ℤ),?_⟩
    change ρ.val/F.ratio.val^(n+1) = _
    rw [zpow_sub₀ F.period_pos.ne',zpow_natCast,hj,pow_mul]
    rfl
  exact (div_le_self ρ.property.le (one_le_pow₀ F.ratio_ge)).trans e.short

variable (h : Arm.Geometry M K) (p : Anchor w) (hr : M.radius*r ≤ 1) (hd : dist w v ≤ 2*r)

def bridge : Arm.Step M w v (subscale F r n) r
    (Arm.firstRadius F (subscale F r n) K (subscale_pos F e.scale n) h.pos) n :=
  Arm.physical h p (subscale_pos F e.scale n) (subscale_eq F r n) hr hd
    (by rw [← (start n e).eq]; exact (start n e).lattice)

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
