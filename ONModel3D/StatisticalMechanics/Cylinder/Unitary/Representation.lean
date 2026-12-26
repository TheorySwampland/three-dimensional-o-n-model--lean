module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Action
public import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic

/-! Strong continuity of the pullback action follows from
continuity of the measure-preserving maps in the compact-open
topology. Translations have discrete topology. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)

theorem continuous_U (y : Square L) (v : W μ β) :
    Continuous fun g => U μ β g y v := by
  have : Measure.Regular (law μ β) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact Continuous.compMeasurePreservingLp (f := fun _ : GroupO N => v)
    continuous_const (continuous_act y) (fun g => preserving μ β g y) (by norm_num)

def full : Representation ℂ (GroupO N × Multiplicative (Square L)) (W μ β) where
  toFun p := U μ β p.1 p.2.toAdd
  map_one' := LinearMap.ext (U_one μ β)
  map_mul' p q := LinearMap.ext (U_mul μ β p.1 q.1 p.2.toAdd q.2.toAdd)

theorem continuous_full (v : W μ β) : Continuous fun p => full μ β p v :=
  continuous_prod_of_discrete_right.mpr fun y => continuous_U μ β y.toAdd v

theorem norm_full (p : GroupO N × Multiplicative (Square L)) (v : W μ β) :
    ‖full μ β p v‖ = ‖v‖ := U_norm μ β _ _ _

def rep : Representation ℂ (H N) (W μ β) where
  toFun h := U μ β h.val 0
  map_one' := LinearMap.ext (U_one μ β)
  map_mul' u v := LinearMap.ext fun w => by
    change U μ β (u.val * v.val) 0 w = U μ β u.val 0 (U μ β v.val 0 w)
    simpa only [add_zero] using U_mul μ β u.val v.val 0 0 w

theorem rep_apply (h : H N) (v : W μ β) : rep μ β h v = U μ β h.val 0 v := rfl

theorem continuous_rep (v : W μ β) : Continuous fun h => rep μ β h v :=
  (continuous_U μ β 0 v).comp continuous_subtypeVal

theorem norm_rep (h : H N) (v : W μ β) : ‖rep μ β h v‖ = ‖v‖ := U_norm μ β _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
