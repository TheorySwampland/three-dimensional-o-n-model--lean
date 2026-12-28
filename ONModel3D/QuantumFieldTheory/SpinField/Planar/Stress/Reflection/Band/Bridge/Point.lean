module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Request

/-! Pointwise partition estimates for a prescribed record of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

open Classical
variable {r : Region}

abbrev Table (r : Region) := Bond (A r) → Bool

def trials (r : Region) : Finset (Table r) := Finset.univ.filter Central

def success (τ : BondState (D r)) (l : Schedule) : Finset (Table r) :=
  (trials r).filter fun b => Links (localState τ b) l

def stage (τ : BondState (D r)) (E : Finset (Table r)) (w : Pattern 2 (D r)) : ℝ :=
  ∑ b ∈ E, jointWeight w (combine τ b)

def fixedMass (τ : BondState (D r)) (u : Pattern 2 (D r)) : ℝ :=
  savedWeight τ u * mult (saved τ)

def point (τ : BondState (D r)) (u : Pattern 2 (D r)) (p : Requests (A r))
    (v : Pattern 2 (A r)) : ℝ :=
  (inner (restrict τ)).partition (coupling (restrict τ) u v) p

variable (τ : BondState (D r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))

theorem fixedMass_nonneg : 0 ≤ fixedMass τ u :=
  mul_nonneg (savedWeight_nonneg _ _) (mult_nonneg _)

private theorem point_eq (p : Requests (A r)) :
    point τ u p v = ∑ b ∈ trials r,
      center (restrict τ) u v b * (inner (restrict τ)).number b p := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro b h hn
  have hb : ¬Central b := fun hc => hn (Finset.mem_filter.mpr ⟨h,hc⟩)
  rw [center_zero _ _ _ hb, zero_mul]

theorem point_lower :
    fixedMass τ u * point τ u [] v ≤ stage τ (trials r) (refill (interior r) u v) * factor r := by
  rw [point_eq, stage, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  have hc : Central b := (Finset.mem_filter.mp hb).2
  have hn : (inner (restrict τ)).Pairs b [] := trivial
  rw [Network.number, ite_eq_left hn, fixedMass, product_eq τ u v hc]
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
    (mult_bound τ hc).1 (mul_nonneg (savedWeight_nonneg τ u) (center_nonneg (restrict τ) u v b)))
    (le_of_eq ?_)) <;> ac_rfl

theorem point_upper {l : Schedule} {p : Requests (A r)}
    (hp : ∀ b, Central b → Links (localState τ b) l → (inner (restrict τ)).Pairs b p) :
    stage τ (success τ l) (refill (interior r) u v) * factor r ≤
      2 ^ count r.s r.L (recState τ) * fixedMass τ u * point τ u p v := by
  rw [point_eq, stage, Finset.mul_sum, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun b => Links (localState τ b) l) (trials r)) ?_)
  · refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hb
    have hc : Central b := (Finset.mem_filter.mp h).2
    rw [Network.number, ite_eq_left (hp b hc h'), fixedMass, product_eq τ u v hc]
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
      (mult_bound τ hc).2 (mul_nonneg (savedWeight_nonneg τ u) (center_nonneg (restrict τ) u v b)))
      (le_of_eq ?_)) <;> ac_rfl
  exact fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (fixedMass_nonneg _ _))
    (mul_nonneg (center_nonneg _ _ _ _) (Network.number_nonneg _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
