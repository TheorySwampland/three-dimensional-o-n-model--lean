module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the one constant from a native price so a completely silent family contributes exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model vacuum pool_count pool_length pool_gap)
open Spherical.Projection.Registration.Patch (pair union)
open Real (exp)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {ζ s : ℝ}

def size (F : Frame κ) (s : ℝ) (g : Graph) :=
  (g.word.1:ℝ) + Network.Flow.count g.word.2 + gapRate F.ratio.val * g.gap s

def native (M : Model F) (s : ℝ) (g : Graph) :=
  M.cost^g.word.1 * M.mark^Network.Flow.count g.word.2 * exp (M.loss * size F s g)

theorem native_pos (M : Model F) (s : ℝ) (g : Graph) : 0 < native M s g :=
  mul_pos (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _)) (Real.exp_pos _)

theorem size_nonneg (F : Frame κ) (s : ℝ) (g : Graph) : 0 ≤ size F s g := by
  have he := gapRate_pos F.ratio.val
  have hl : 0 ≤ g.gap s := Atlas.Gap.nonneg ..
  unfold size
  positivity

theorem constant (M : Model F) (s : ℝ) (g : Graph) :
    M.price s g = exp M.loss * native M s g := by
  have he : Model.extent F g s = 1+size F s g := by unfold Model.extent size; ring
  rw [Model.price,he,mul_add,mul_one,Real.exp_add,native]
  ring

theorem vacuum_native (M : Model F) (s : ℝ) : native M s vacuum = 1 := by
  have hc : Network.Flow.count vacuum.word.2 = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hg : vacuum.gap s = 0 := by
    have : IsEmpty (Fin vacuum.word.1) := inferInstanceAs (IsEmpty (Fin 0))
    simp [Graph.gap,Atlas.Gap.total,Atlas.Gap.density,Atlas.Gap.mass,Atlas.Gap.cover]
  simp only [native,size,hc,hg,show vacuum.word.1 = 0 from rfl,
    pow_zero,Nat.cast_zero,mul_zero,add_zero,Real.exp_zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
