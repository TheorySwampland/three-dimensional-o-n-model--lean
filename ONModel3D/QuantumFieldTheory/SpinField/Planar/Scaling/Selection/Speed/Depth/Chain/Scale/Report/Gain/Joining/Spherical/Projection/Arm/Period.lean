module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The lattice of units is preserved simultaneously at all levels
of a tower. Each edge uses the true ratio to the power one plus
the number of marks attached on that edge. -/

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
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F} {τ : ℝ} {u : I → Space} {q : J → Space} {x : I} {y : J}

open Atlas (Cell)

variable {K : ℝ} {m : ℕ}

def GridUnit (F : Frame κ) (K : ℝ) (n : ℕ) := ∃ j : ℤ, K*(1/(n:ℝ)) = F.period^j

theorem down (h : GridUnit F K n) (hb : (b:ℝ) = F.ratio.val^m) :
    GridUnit F K (n*b) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j-((F.long*m:ℕ):ℤ),?_⟩
  rw [zpow_sub₀ F.period_pos.ne',zpow_natCast,← hj,Nat.cast_mul,hb,pow_mul]
  change K*(1/((n:ℝ)*F.ratio.val^m)) = K*(1/(n:ℝ))/F.ratio.val^m
  simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc]

def cells (h : Geometry M K) (hu : GridUnit F K n) (hn : 0 < n)
    (hr : M.radius*(1/(n:ℝ)) ≤ 1) (hb : (b:ℝ) = F.ratio.val^(m+1))
    (hp : 0 < b) (z : Cell (n*b)) :
    Step M z.center (Cell.parent hp z).center (1/((n*b:ℕ):ℝ)) (1/(n:ℝ))
      (firstRadius F (1/((n*b:ℕ):ℝ)) K (by positivity) h.pos) m := by
  refine physical h (Anchor.cell z) (by positivity) ?_ hr ?_ (down hu hb)
  · rw [Nat.cast_mul,← hb]
    field_simp
  rw [← div_eq_mul_one_div]
  exact Cell.parent_dist hp z

theorem outer {β : ℕ} (hβ : F.period = β) (p l : ℕ) :
    GridUnit F (F.period^p) (β^l) := by
  refine ⟨(p:ℤ)-(l:ℤ),?_⟩
  rw [zpow_sub₀ F.period_pos.ne',zpow_natCast,zpow_natCast,Nat.cast_pow,hβ,
    ← div_eq_mul_one_div]

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
