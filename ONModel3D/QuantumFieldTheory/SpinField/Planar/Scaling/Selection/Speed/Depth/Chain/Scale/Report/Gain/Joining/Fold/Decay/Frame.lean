module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Measure every transported test in the law at the terminal time.
Subtracting its own mean changes the bound on any scalar representative
by at most a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

def erase (p : Letters A) (M : ℕ) : Module.End ℝ (Test A M) :=
  LinearMap.id - Reverse.average p M M

omit [MeasurableSingletonClass A] in
theorem erase_apply (p : Letters A) (f : Test A M) (x : Word A M) :
    erase p M f x = f x - Meet.Mixing.mean p (box M) f := rfl

theorem erase_bound {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    (hr : 1 ≤ r) (f : Test A M) :
    normAt p r (erase p M f) ≤ 2*normAt p r f := by
  rw [erase,LinearMap.sub_apply,LinearMap.id_apply,two_mul]
  exact (normAt_sub p hr _ _).trans (add_le_add le_rfl
    (Reverse.average_norm p p hp hr M f))

theorem erase_const {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (u : Letters A)
    (f : Test A M) : erase p M (Reverse.average u M M f) = 0 := by
  have hm : Meet.Mixing.mean p (box M) (fun _ => Meet.Mixing.mean u (box M) f) =
      Meet.Mixing.mean u (box M) f :=
    (Meet.Taylor.table p hp (box M)).mean_const _
  exact funext fun x => sub_eq_zero.mpr hm.symm

theorem norm_triangle {p : Letters A} (hp : ∀ S x, 0 < entries p S x)
    (hr : 1 ≤ r) (f g : Test A M) :
    normAt p r f ≤ normAt p r g + normAt p r (f-g) := by
  have he : normAt p r (g-f) = normAt p r (f-g) := by
    apply (pow_left_inj₀ (normAt_nonneg ..) (normAt_nonneg ..) (by omega : r ≠ 0)).mp
    rw [Reverse.normAt_power hp hr,Reverse.normAt_power hp hr]
    simp only [Pi.sub_apply,abs_sub_comm]
  have hh := normAt_sub p hr g (g-f)
  rw [sub_sub_cancel,he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
