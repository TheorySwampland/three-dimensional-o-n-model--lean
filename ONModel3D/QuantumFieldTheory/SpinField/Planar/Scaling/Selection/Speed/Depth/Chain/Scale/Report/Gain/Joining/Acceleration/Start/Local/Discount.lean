module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Rebate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Transport

/-! The Borel test for each input is selected by its integer depth.
Translations preserve both depths, so the adjusted layers obey the same
translation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

namespace Row

variable {a C : ℝ} (ha : 1 ≤ a)

def discount (P : Row F u r X C) : Row F u r X C where
  run w := reduce ha (depth w) (P.run w)
  test f := by
    let g := fun y : Fiber F u r X × ℕ => N.eval _ (P.run y.1) (testAt ha y.2 f)
    have hg : Measurable g := measurable_from_prod_countable_left fun n => P.test (testAt ha n f)
    exact hg.comp (measurable_id.prodMk depth_measurable)
  nonneg := P.nonneg
  bound w := ((reduce ha (depth w)).le_of_opNorm_le_of_le
    (reduce_norm ha _) (P.bound w)).trans_eq (one_mul _)
  located w _ hy hw f hf := by
    rw [reduce_eval]
    apply P.located w hy hw
    intro x hx hc
    rw [testAt_apply,hf x hx hc,mul_zero]

theorem discount_eval (P : Row F u r X C) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((P.discount ha).run w) f = N.eval _ (P.run w) (testAt ha (depth w) f) := rfl

open Support (slide)
open Letter.Period.Magnetic.Placement (marks_shift)
open Letter.Period.Magnetic.Placement renaming translate → moveGraph
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {Y : Finset Site} {z : Site}

theorem depth_slide (e : Register.shift z X = Y) (w : Fiber F u r X) :
    depth (slide e w) = depth w :=
  by
    change Flow.count (moveGraph (r • embed z) w.val).2 = Flow.count w.val.2
    exact Finset.sum_congr rfl fun _ _ => marks_shift _ _

theorem testAt_slide (e : Register.shift z X = Y) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) (g : Table.Map (Site × Fiber F u r Y))
    (h : ∀ x q, g (z+x,slide e q) = f (x,q)) (x : Site) (q : Fiber F u r X) :
    testAt ha (depth (slide e w)) g (z+x,slide e q) = testAt ha (depth w) f (x,q) := by
  rw [testAt_apply,testAt_apply,h,depth_slide,depth_slide]

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
