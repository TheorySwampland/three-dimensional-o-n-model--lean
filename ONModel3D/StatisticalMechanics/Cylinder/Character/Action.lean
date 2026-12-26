module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Rotation
import Mathlib.Tactic

/-! The internal action on a transfer eigenspace. Inverse
pullback gives the composition order used for representations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Spectral Vacuum

variable {N L : ℕ+} {β b E : ℝ}

def action (N L : ℕ+) (β b E : ℝ) :
    Representation ℂ (GroupO N) (level N L β b E) where
  toFun g := block (turn L g⁻¹) (turn_preserving L g⁻¹) (kernel_turn β g⁻¹) b E
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext (ContinuousMap.ext fun s => ?_)
    change v.val (turn L (1 : GroupO N)⁻¹ s) = v.val s
    rw [inv_one,turn_one]
  map_mul' g h := by
    refine LinearMap.ext fun v => Subtype.ext (ContinuousMap.ext fun s => ?_)
    change v.val (turn L (g*h)⁻¹ s) = v.val (turn L h⁻¹ (turn L g⁻¹ s))
    rw [mul_inv_rev,turn_mul]

theorem action_apply (g : GroupO N) (v : level N L β b E) (s : Layer N L) :
    (action N L β b E g v).val s = v.val (turn L g⁻¹ s) := rfl

theorem continuous_action (v : level N L β b E) :
    Continuous fun g => action N L β b E g v := by
  have he : Continuous fun p : GroupO N × Layer N L => (p.1⁻¹,p.2) :=
    continuous_fst.inv.prodMk continuous_snd
  have hc := (Spectral.continuous_turn N L).comp he
  have hu := v.val.continuous.comp hc
  simp only [Function.comp_def] at hu
  have h : Continuous fun g => (action N L β b E g v).val := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [action_apply]
    exact hu
  exact continuous_induced_rng.mpr h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
