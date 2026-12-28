module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Linear

/-! Drop the avoidance restrictions on the rejected trajectories.
The screen now depends only on the first pair, and the entire
second pair factors out with its unrestricted terminal reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}
variable {D H : I → Prop} {T : Test I} {x y : I} {U V : I × I}

def rejected (H : I → Prop) (T : Test I) (z U : I × I) (p : I → ℝ) :=
  two g H z p fun a r s => if T p r s then 0 else read g s (pair a) (pair U)

def missed (D H : I → Prop) (T : Test I) (x : I) (U : I × I) :=
  two g D (x,x) 1 fun z _ p => rejected g H T z U p

/-- The factor two accounts for the terminal assignments of the
second bridge, including coincident endpoints. -/
def failure (D H : I → Prop) (T : Test I) (x : I) (U : I × I) :=
  2 * missed g D H T x U

private theorem measurable_rejection
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (U a : I × I) :
    Measurable fun z : (I → ℝ) × (I → ℝ) × (I → ℝ) =>
      if T z.1 z.2.1 z.2.2 then 0 else read g z.2.2 (pair a) (pair U) :=
  Measurable.ite ht measurable_const
    ((measurable_read g _ _).comp (measurable_snd.comp measurable_snd))

theorem measurable_rejected
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (H : I → Prop) (z U : I × I) : Measurable (rejected g H T z U) :=
  measurable_two' g H z
    (fun p a r s => if T p r s then 0 else read g s (pair a) (pair U))
    (measurable_rejection g ht U) measurable_id

theorem failure_product
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2}) :
    clear g D H (fun p r s => ¬ T p r s) x y U V ≤
      missed g D H T x U * two g D (y,y) 1 (fun w _ q => read g q (pair w) (pair V)) := by
  unfold clear missed
  rw [mul_comm,← two_scale g D 1 (x,x) (F := fun z _ p => rejected g H T z U p)
    (fun z => (measurable_rejected g ht H z U).comp measurable_snd)]
  apply traced_le g zero_le_one
  intro z i _ p _ hp
  rw [mul_comm,← two_scale g D 1 (y,y) (F := fun w _ q => read g q (pair w) (pair V))
    (fun w => (measurable_read g _ _).comp measurable_snd)]
  apply traced_le g zero_le_one
  intro w j _ q _ hq
  unfold rejected
  rw [mul_comm,← two_scale g H p z
    (F := fun a r s => if T p r s then 0 else read g s (pair a) (pair U))
    (fun a => (measurable_rejection g ht U a).comp measurable_prodMk_left)]
  apply traced_le g hp.nonneg
  intro a k r s _ hs
  split
  · rename_i h
    rw [ite_eq_right h.1,mul_comm]
    exact mul_le_mul' (tail_read g w V (i++k) hq.nonneg) (tail_read g a U j hs.nonneg)
  · exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
