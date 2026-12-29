module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Chain
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Abel

/-! The unreduced resolvent and the finite-channel Schur factor are
invertible at the same points once the marked resolvent exists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew

open scoped Ring

variable {𝕜 X E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

def markedSum (R t : X →L[𝕜] X) : X →L[𝕜] X :=
  t * (1-R*t)⁻¹ʳ

def core (f : E →L[𝕜] X) (g : X →L[𝕜] E) (D : E →L[𝕜] E) (t : X →L[𝕜] X) :
    E →L[𝕜] E :=
  g.comp f - g.comp ((markedSum (remainder f g D) t).comp f)

private theorem one_sub_comp_unit (a : E →L[𝕜] X) (b : X →L[𝕜] E)
    (h : IsUnit (1-b.comp a)) : IsUnit (1-a.comp b) := by
  let w := (1-b.comp a)⁻¹ʳ
  have hw (y : E) : w y - b (a (w y)) = y :=
    congrArg (fun T : E →L[𝕜] E => T y) (Ring.mul_inverse_cancel _ h)
  have hw' (y : E) : w (y - b (a y)) = y :=
    congrArg (fun T : E →L[𝕜] E => T y) (Ring.inverse_mul_cancel _ h)
  refine ⟨⟨_,1+a.comp (w.comp b),?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    change x + a (w (b x)) - a (b (x + a (w (b x)))) = x
    rw [map_add,map_add]
    calc
      _ = x + (a (w (b x)) - a (b (a (w (b x))))) - a (b x) := by abel
      _ = x := by rw [← map_sub,hw,add_sub_cancel_right]
  · apply ContinuousLinearMap.ext
    intro x
    change x - a (b x) + a (w (b (x - a (b x)))) = x
    rw [map_sub,hw',sub_add_cancel]

theorem marked_mul (R t : X →L[𝕜] X) (hU : IsUnit (1-R*t)) :
    markedSum R t * (1-R*t) = t := by
  rw [markedSum,mul_assoc,Ring.inverse_mul_cancel _ hU,mul_one]

/-- Invertibility of the full resolvent is tested on the channel space. -/
theorem unmarked_iff (f : E →L[𝕜] X) (g : X →L[𝕜] E) (D : E →L[𝕜] E)
    (t : X →L[𝕜] X) (hDC : D * g.comp f = 1) (hCD : g.comp f * D = 1)
    (hU : IsUnit (1-remainder f g D*t)) :
    IsUnit (1-t) ↔ IsUnit (core f g D t) := by
  let R := remainder f g D
  let M := markedSum R t
  let a := f.comp D
  let b := g.comp M
  have hm (x : X) : M ((1-R*t) x) = t x :=
    congrArg (fun T : X →L[𝕜] X => T x) (marked_mul R t hU)
  have hfactor : 1-t = (1-a.comp b)*(1-R*t) := by
    apply ContinuousLinearMap.ext
    intro x
    change x-t x = (1-R*t) x - a (g (M ((1-R*t) x)))
    rw [hm]
    change x-t x = x - (t x - f (D (g (t x)))) - f (D (g (t x)))
    abel
  have hCD' (y : E) : g (f (D y)) = y :=
    congrArg (fun T : E →L[𝕜] E => T y) hCD
  have hcore : 1-b.comp a = core f g D t * D := by
    apply ContinuousLinearMap.ext
    intro y
    change y - b (f (D y)) = g (f (D y)) - b (f (D y))
    rw [hCD']
  have hD : IsUnit D := ⟨⟨D,g.comp f,hDC,hCD⟩,rfl⟩
  calc
    IsUnit (1-t) ↔ IsUnit (1-a.comp b) := by
      rw [hfactor,← hU.unit_spec]
      exact Units.isUnit_mul_units _ _
    _ ↔ IsUnit (1-b.comp a) :=
      ⟨one_sub_comp_unit b a,one_sub_comp_unit a b⟩
    _ ↔ IsUnit (core f g D t) := by
      rw [hcore,← hD.unit_spec]
      exact Units.isUnit_mul_units _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew
end
