module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample.Product

/-! Compare the conditional success and trial sums with the two
partitions of the contracted network. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample

open StatisticalMechanics
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band
open Stress.Fixed.Gap.Arm.Band.Path
open Stress.Fixed.Gap.Arm.Band.Bridge
open Classical

variable {r : Region} (d : ℝ) (τ : BondState (D r)) (u : Pattern 2 (D r))

def weighted (E : Finset (Table r)) (w : Pattern 2 (D r)) : ℝ :=
  ∑ b ∈ E, Expansion.joint d w (combine τ b)

def fixed (u : Pattern 2 (D r)) : ℝ := outerWeight d τ u * mult (saved τ)

def value (u : Pattern 2 (D r)) (p : Requests (A r)) (v : Pattern 2 (A r)) : ℝ :=
  (inner (restrict τ)).partition (rates d (restrict τ) u v) p

theorem fixed_nonneg : 0 ≤ fixed d τ u :=
  mul_nonneg (outer_nonneg d _ _) (mult_nonneg _)

variable (v : Pattern 2 (A r))

private theorem value_eq (p : Requests (A r)) :
    value d τ u p v = ∑ b ∈ trials r,
      innerWeight d (restrict τ) u v b * (inner (restrict τ)).number b p := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro b h hn
  have hb : ¬Central b := fun hc => hn (Finset.mem_filter.mpr ⟨h,hc⟩)
  rw [inner_zero _ _ _ _ hb, zero_mul]

theorem lower :
    fixed d τ u * value d τ u [] v ≤
      weighted d τ (trials r) (refill (interior r) u v) * factor r := by
  rw [value_eq, weighted, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  have hc : Central b := (Finset.mem_filter.mp hb).2
  have hn : (inner (restrict τ)).Pairs b [] := trivial
  rw [Network.number, ite_eq_left hn, fixed, product_eq d τ u v hc]
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
    (mult_bound τ hc).1 (mul_nonneg (outer_nonneg d τ u) (inner_nonneg d (restrict τ) u v b)))
    (le_of_eq ?_)) <;> ac_rfl

theorem upper {l : Schedule} {p : Requests (A r)}
    (hp : ∀ b, Central b → Links (localState τ b) l → (inner (restrict τ)).Pairs b p) :
    weighted d τ (success τ l) (refill (interior r) u v) * factor r ≤
      2 ^ count r.s r.L (recState τ) * fixed d τ u * value d τ u p v := by
  rw [value_eq, weighted, Finset.mul_sum, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun b => Links (localState τ b) l) (trials r)) ?_)
  · refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hb
    have hc : Central b := (Finset.mem_filter.mp h).2
    rw [Network.number, ite_eq_left (hp b hc h'), fixed, product_eq d τ u v hc]
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
      (mult_bound τ hc).2 (mul_nonneg (outer_nonneg d τ u) (inner_nonneg d (restrict τ) u v b)))
      (le_of_eq ?_)) <;> ac_rfl
  exact fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (fixed_nonneg d _ _))
    (mul_nonneg (inner_nonneg d _ _ _ _) (Network.number_nonneg _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample
end
