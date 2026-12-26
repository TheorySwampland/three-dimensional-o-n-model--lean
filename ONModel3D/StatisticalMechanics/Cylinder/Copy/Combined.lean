module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Trace
import Mathlib.Tactic

/-! Simultaneous rotation and translation at the seam. The inverse
rotation is the one appearing in the representation on waves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open MeasureTheory
open LinearMap (trace)

variable {N L : ℕ+} {β b E : ℝ}

def combined (g : GroupO N) (y : Square L) : Layer N L ≃ₜ Layer N L :=
  (Vacuum.turn L g⁻¹).trans (translate N y)

theorem combined_apply (g : GroupO N) (y : Square L) (s : Layer N L) :
    combined g y s = translate N y (Vacuum.turn L g⁻¹ s) := rfl

theorem combined_zero (g : GroupO N) :
    combined g (0 : Square L) = Vacuum.turn L g⁻¹ :=
  Homeomorph.ext fun s => translate_zero (Vacuum.turn L g⁻¹ s)

theorem combined_one (N : ℕ+) (y : Square L) : combined (1 : GroupO N) y = translate N y := by
  refine Homeomorph.ext fun s => ?_
  rw [combined_apply,inv_one,Spectral.turn_one]

theorem combined_preserving (g : GroupO N) (y : Square L) :
    MeasurePreserving (combined g y) (Vacuum.law N L) (Vacuum.law N L) :=
  (translate_preserving N y).comp (Vacuum.turn_preserving L g⁻¹)

theorem kernel_combined (β : ℝ) (g : GroupO N) (y : Square L) (s t : Layer N L) :
    kernel β (combined g y s) (combined g y t) = kernel β s t := by
  rw [combined_apply,combined_apply,kernel_translate,Vacuum.kernel_turn]

theorem continuous_combined (N : ℕ+) (y : Square L) :
    Continuous fun p : GroupO N × Layer N L => combined p.1 y p.2 :=
  (translate N y).continuous.comp ((Spectral.continuous_turn N L).comp
    ((continuous_inv.comp continuous_fst).prodMk continuous_snd))

theorem action_mul_pull (g : GroupO N) (y : Square L) :
    Character.action N L β b E g * pull N L β b E y =
      Spectral.block (combined g y) (combined_preserving g y) (kernel_combined β g y) b E :=
  LinearMap.ext fun _ => Subtype.ext rfl

theorem trace_combined (hb : 0 < b) (g : GroupO N) (k : Momentum) :
    trace ℂ _ (restricted N L β b E (some k) g) =
      coeff (reduce L k) (fun y => trace ℂ _
        (Spectral.block (combined g y) (combined_preserving g y) (kernel_combined β g y) b E)) := by
  rw [trace_restricted hb]
  simp_rw [action_mul_pull]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
