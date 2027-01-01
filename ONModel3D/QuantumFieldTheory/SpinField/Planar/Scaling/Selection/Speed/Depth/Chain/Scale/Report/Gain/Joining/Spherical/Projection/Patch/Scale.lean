module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Rod
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Period
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A mesh with a small enough coarsest chart provides every
intermediate measurement for every edge below it. The allowed size
depends on the frame and graph price, independently of the depth. -/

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

structure Mesh (M : Model F) (K : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  lattice : Arm.GridUnit F K n
  radius : M.radius*(1/(n:ℝ)) ≤ 1
  cap : M.guard*(M.radius*(32*(1/(n:ℝ)))) ≤ 1/8
  short : K*(1/(n:ℝ)) ≤ 1/4

namespace Mesh

variable (e : Mesh M K n) (d : Arm.Geometry M K)
    (hb : (b:ℝ) = F.ratio.val^(m+1)) (hp : 0 < b)

def pitch : Spacing := ⟨K*(1/(n:ℝ)),mul_pos d.pos (by have := e.pos; positivity)⟩

theorem unit : UnitAt F K (1/(n:ℝ)) (e.pitch d) :=
  ⟨by have := e.pos; positivity,rfl,e.lattice,e.short⟩

include e d hb hp in
theorem down : Mesh M K (n*b) := by
  have hn := e.pos
  have hl : 1/((n*b:ℕ):ℝ) ≤ 1/(n:ℝ) := by
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_right n hp)
  exact ⟨mul_pos hn hp,Arm.down e.lattice hb,
    (mul_le_mul_of_nonneg_left hl M.radius_pos.le).trans e.radius,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (by norm_num)) M.radius_pos.le)
        (zero_le_one.trans M.guard_pos)).trans e.cap,
    (mul_le_mul_of_nonneg_left hl d.pos.le).trans e.short⟩

include hb hp in
theorem depth : F.ratio.val^(m+1)*(1/((n*b:ℕ):ℝ)) = 1/(n:ℝ) := by
  rw [Nat.cast_mul,← hb]
  have hb' : (b:ℝ) ≠ 0 := by positivity
  rw [div_eq_mul_inv,mul_inv,one_mul,mul_left_comm,mul_inv_cancel₀ hb',mul_one,one_div]

include e d hb hp in
theorem rod : Arm.Rod M K (1/((n*b:ℕ):ℝ)) (m+1) := by
  refine ⟨d,by have := e.pos; positivity,?_,Arm.down e.lattice hb⟩
  rw [depth hb hp]
  exact e.radius

include e hb hp in
theorem guard :
    M.guard*(M.radius*(32*(F.ratio.val^(m+1)*(1/((n*b:ℕ):ℝ))))) ≤ 1/8 := by
  rw [depth hb hp]
  exact e.cap

include e hb hp in
theorem small :
    K*(F.ratio.val^(m+1)*(1/((n*b:ℕ):ℝ))) ≤ 1/4 := by
  rw [depth hb hp]
  exact e.short

end Mesh

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
