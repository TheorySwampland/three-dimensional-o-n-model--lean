module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A template in the spherical chart is the same pattern with
narrower magnetic units. Its exact conversion MarkStep.Top.factor is the one
in the registered emission operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Footprint (realize)

theorem tiny_le (h : Patch.Ready M K t) : t.val ≤ F.ends.unit.val := by
  have he := h.fit.pos
  have hp := M.spacing
  have h₁ : F.protect ≤ 5*M.guard := by
    linarith only [hp,he,mul_le_mul_of_nonneg_left F.period_gt.le he.le]
  apply le_of_mul_le_mul_left _ he
  exact (mul_le_mul_of_nonneg_right h₁ t.property.le).trans
    ((mul_assoc ..).le.trans h.tiny.clear)

theorem pattern_bond (p : Flow.Pattern) (ht : t.val ≤ ρ.val) :
    Bonds (p.at ρ Frame.unit) (p.at t Frame.unit) := by
  refine ⟨(p.at t Frame.unit).2,rfl,fun _ => ⟨rfl,rfl,rfl,?_,fun h => (h rfl).elim⟩⟩
  change t.val*1 ≤ ρ.val*1
  exact mul_le_mul_of_nonneg_right ht zero_le_one

theorem pattern_factor (δ : ℝ) (p : Flow.Pattern) (t : Spacing) :
    MarkStep.Top.factor δ (p.at t Frame.unit) = (t.val^δ)^p.size := by
  change (∏ _i : Fin p.size, (t.val*(1:ℝ))^δ) = _
  rw [mul_one,prod_const,card_univ,Fintype.card_fin]

theorem template_ratio (δ : ℝ) (F : Frame κ) (t : Spacing) (j : Fin F.ends.count) :
    ratio δ (F.lowWord j) ((F.ends.inner j).at t Frame.unit) = Patch.factor F t δ j := by
  rw [ratio,Frame.lowWord,pattern_factor,pattern_factor,← div_pow,Patch.factor,
    Real.div_rpow F.ends.unit.property.le t.property.le]

theorem pattern_image {v : Space} (z : Anchor v) (ρ t : Spacing) (p : Flow.Pattern) :
    realize z ρ (p.at t Frame.unit) = Patch.image z ρ t p := by
  change Graph.single z.pole z.norm
    (Letter.Period.Magnetic.Placement.place z.center ρ (p.at t Frame.unit)) =
      Graph.single z.pole z.norm (p.at t (z.center,ρ))
  refine congrArg (Graph.single z.pole z.norm) (congrArg (Sigma.mk p.size) ?_)
  funext i
  have hc : ρ.val • ((0:Point 2) + (1:ℝ) • p.point i) + z.center =
      z.center + ρ.val • p.point i := by rw [one_smul,zero_add,add_comm]
  have hu : ρ * (t*Frame.unit.2) = t*ρ := by
    apply Subtype.ext
    change ρ.val * (t.val*1) = t.val * ρ.val
    rw [mul_one,mul_comm]
  exact congrArg Sum.inl (Prod.ext hc (Prod.ext hu rfl))

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
