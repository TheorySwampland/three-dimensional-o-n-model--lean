module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The compact spectral theorem gives a Hilbert sum of all eigenspaces.
The null space is kept here to make Parseval valid for every layer vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

/-- Hilbert eigenspace, including the null space. -/
abbrev room (N L : ℕ+) (β : ℝ) (z : ℂ) :=
  Module.End.eigenspace (T N L β).toLinearMap z

theorem resolution (N L : ℕ+) (β : ℝ) :
    IsHilbertSum ℂ (fun z => room N L β z) (fun z => (room N L β z).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal _ (Vacuum.symmetric N L β).orthogonalFamily_eigenspaces ?_
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (Vacuum.compact_T N L β) (Vacuum.symmetric N L β), Submodule.bot_orthogonal_eq_top]

/-- Orthogonal component of a layer vector in a single eigenspace. -/
def part (β : ℝ) (z : ℂ) : Space N L →L[ℂ] room N L β z :=
  (lp.evalCLM ℂ (fun w => room N L β w) 2 z).comp
    (resolution N L β).linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

theorem part_inner (β : ℝ) (z : ℂ) (x : Space N L) (a : room N L β z) :
    ⟪part β z x,a⟫_ℂ = ⟪x,a.val⟫_ℂ := by
  classical
  let h := resolution N L β
  change ⟪h.linearIsometryEquiv x z,a⟫_ℂ = _
  refine (lp.inner_single_right (𝕜 := ℂ) (G := fun w => room N L β w) z a
    (h.linearIsometryEquiv x)).symm.trans ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip,
    h.linearIsometryEquiv_symm_apply_single a]
  rfl

theorem parseval (β : ℝ) (x y : Space N L) :
    HasSum (fun z : ℂ => ⟪part β z x, part β z y⟫_ℂ) ⟪x,y⟫_ℂ := by
  let e := (resolution N L β).linearIsometryEquiv
  have h := lp.hasSum_inner (𝕜 := ℂ) (e x) (e y)
  rw [e.inner_map_map] at h
  exact h

theorem parseval_norm (β : ℝ) (x : Space N L) :
    HasSum (fun z : ℂ => ‖part β z x‖^2) (‖x‖^2) := by
  have h := Complex.reCLM.hasSum (parseval β x x)
  change HasSum (fun z : ℂ => RCLike.re ⟪part β z x,part β z x⟫_ℂ)
    (RCLike.re ⟪x,x⟫_ℂ) at h
  have he : (fun z : ℂ => RCLike.re ⟪part β z x,part β z x⟫_ℂ) =
      (fun z => ‖part β z x‖^2) := funext fun z => inner_self_eq_norm_sq (𝕜 := ℂ) (part β z x)
  rw [he,inner_self_eq_norm_sq] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
