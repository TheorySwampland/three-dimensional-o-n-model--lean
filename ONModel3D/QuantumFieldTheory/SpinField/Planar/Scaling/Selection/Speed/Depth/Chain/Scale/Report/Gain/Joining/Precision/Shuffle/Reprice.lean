module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Recipe

/-! Changing the terminal width of a marked measure preserves its registration set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)

def reprice (F : Frame κ) (u r : ℝ) (X : Finset Site)
    (I : Type) [MeasurableSpace I] (h : a.val ≤ b.val) :
    N (I × Fiber F u r X) →L[ℝ] N (I × Fiber F u r X) :=
  N.push id (fun w => damp F (b.val-a.val) w.2.val) measurable_id
    ((measurable_damp _ _).comp (measurable_subtypeVal.comp measurable_snd)) zero_le_one
    (fun _ => damp_bound _ (sub_nonneg.mpr h) _)

/-- The unweighted insertion is the same at all allowed widths. -/
def Natural : Prop := ∀ a b : Wide, η.val ≤ a.val → ∀ h : a.val ≤ b.val, b.val ≤ θ.val →
  ∀ i w, reprice F u r X Site h (D.run b i w) =
    damp F (b.val-a.val) w.val • D.run a i w

theorem Natural.visit (h : D.Natural) (ha : η.val ≤ a.val) (hab : a.val ≤ b.val)
    (hb : b.val ≤ θ.val) (i : ℕ) (w : Mark F u r X) :
    reprice F u r X (Finset Site) hab (D.visit b i w) =
      damp F (b.val-a.val) w.2.val • D.visit a i w := by
  rw [Bare.visit,Bare.visit,← map_smul,← h a b ha hab hb i w.2]
  apply N.ext
  intro f
  simp only [reprice,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ (D.run b i w.2)) (Table.ext fun y => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

theorem damp_sum (F : Frame κ) (x y z : ℝ) (h : x+y = z) (w : Flow.Family) :
    damp F x w * damp F y w = damp F z w := by
  rw [damp,damp,damp,← Real.exp_add,← add_mul,← neg_add,h]

theorem reprice_self (a : Wide) (P : N (Mark F u r X)) :
    reprice F u r X (Finset Site) (a := a) le_rfl P = P := by
  apply N.ext
  intro f
  rw [reprice,N.eval_push]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  rw [N.pull_apply,damp,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
