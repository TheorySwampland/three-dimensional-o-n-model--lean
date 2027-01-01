module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Measure
import Mathlib.Tactic.Linarith

/-! The exterior is kept fixed while one input and all of its
outputs stay in the same child cap. Reflection transports this
entire separation condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

structure Remote (M : Model F) (n : ℕ) (v : Space) (O : Graph) : Prop where
  packed : Patch.Cut.Packed M O
  far : ∀ i, M.radius*((1/(n:ℝ))/2) + M.guard*O.finalScale F.ratio.val i <
    dist (O.point i) v

variable {O : Graph}

theorem Remote.mirror (hO : Remote M n v O) : Remote M n (Atlas.flip v) O.mirror := by
  refine ⟨⟨Reflected.protect hO.packed.safety,Reflected.internal hO.packed.internal,
    Reflected.small hO.packed.small⟩,?_⟩
  intro i
  change Fin O.word.1 at i
  rw [Reflected.final,Reflected.point,Atlas.flip_dist]
  exact hO.far i

theorem Remote.cuts (hO : Remote M n v O) (hl : 12 ≤ F.long)
    (he : M.guard = 16*(F.protect*F.period)) : Outside h v O :=
  outside h hl he hO.packed hO.far

theorem Remote.joined (hO : Remote M n v O) (hr : M.radius*σ ≤ 1)
    (hg : Tight M n v g) : Patch.Cut.Packed M (Patch.union g O) := by
  have h₁ (i) : dist (g.point i) v + M.guard*g.finalScale B i ≤ M.radius*(σ/2) :=
    Arm.old hg i
  have h₂ : Patch.Cut.Packed M g :=
    ⟨hg.2.1,hg.2.2.1,fun i => by
      linarith only [h₁ i,hr,dist_nonneg (x := g.point i) (y := v)]⟩
  refine h₂.union hO.packed fun i j => ?_
  have ht := dist_triangle (O.point j) (g.point i) v
  rw [dist_comm (O.point j) (g.point i)] at ht
  linarith only [ht,hO.far j,h₁ i]

include h in
theorem tight_initial {x : Cell (n*b)} (hg : M.Valid Cell.center ε {x} g) :
    Tight M n x.center g := by
  have hs := half_level h (Nat.zero_le m)
  rw [level,pow_zero,one_mul] at hs
  refine Model.recenter hg fun y hy => ⟨(),Finset.mem_singleton_self _,?_⟩
  rw [Finset.mem_singleton.mp hy,dist_self,zero_add]
  exact mul_le_mul_of_nonneg_left hs M.radius_pos.le

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
