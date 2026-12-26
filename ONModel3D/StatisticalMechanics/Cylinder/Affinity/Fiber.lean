module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Projection
public import ONModel3D.StatisticalMechanics.Cylinder.Local.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Model.Continuous

/-! View the stabilizer projection as a function of the first column alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

variable {R : Action N d}

/-- The inner integration on a right coset of the first-axis stabilizer. -/
def fiber (β : ℝ) (R : Action N d) (r : ℕ) (y : Square L) (g : GroupO N) :=
  Model.K R g 1 (Local.test β r g y)

theorem fiber_eq (β : ℝ) (R : Action N d) (r : ℕ) (y : Square L) (g : GroupO N) :
    fiber β R r y g = ∫ h : H N, conj (LinearMap.trace ℂ _ (R (g*h.val))) *
      (I β r (g*h.val) y : ℂ) ∂haar (H N) := by
  simp only [fiber, Model.K, Local.test, mul_one]

theorem fiber_test (β : ℝ) (R : Action N d) (r : ℕ) (y : Square L) (g : GroupO N) :
    fiber β R r y g = Unitary.test (Facing.law N L β) β R g y
      (vector N L β r) (vector N L β r) := by
  simp only [fiber_eq, Unitary.test, inner_eq]

theorem continuous_fiber (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L) :
    Continuous (fiber β R r y) := by
  apply Model.continuous_joint hR 1 continuous_id
  exact Complex.continuous_ofReal.comp <| (continuous_I N β r y).comp <|
    continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)

def spherical (β : ℝ) (R : Action N d) (r : ℕ) (y : Square L) (s : Spin N) :=
  fiber β R r y (Frame.pick s)

theorem spherical_column (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L) (g : GroupO N) :
    spherical β R r y (Direction.column g) = fiber β R r y g := by
  obtain ⟨k,hk⟩ := Frame.same_column (Frame.pick_spec (Direction.column g)).symm
  let F := fun h : H N => conj (LinearMap.trace ℂ _ (R (g*h.val))) * (I β r (g*h.val) y : ℂ)
  have hc : Continuous F :=
    (Complex.continuous_conj.comp ((Character.continuous_trace hR.2.1).comp
      (continuous_const.mul continuous_subtypeVal))).mul (Local.continuous_test β r g y)
  have hp := measurePreserving_mul_left (haar (H N)) k
  rw [spherical, fiber_eq, fiber_eq]
  change _ = ∫ h, F h ∂haar (H N)
  conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [hk, mul_assoc, F, Subgroup.coe_mul]

theorem measurable_spherical (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L) :
    StronglyMeasurable (spherical β R r y) :=
  ((continuous_fiber β hR r y).measurable.comp (Frame.measurable_pick N)).stronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
