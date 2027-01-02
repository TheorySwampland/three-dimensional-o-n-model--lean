module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Source

/-! Place a bounded analytic table in one discounted time slot. Removing the discount recovers the original value exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time.Adjust

open Filter Network
open Network.Flow (Wide Frame)
open scoped Topology

variable {P : Type*} [MeasurableSpace P] {τ : ℝ}


def slot (τ : ℝ) (m : ℤ) : Table.Map (Wide × P) →L[ℝ] Slots P :=
  Flow.pullback omitTime measurable_omitTime
    (fun p => if p.2.1 = m then (τ^m.natAbs)⁻¹ else 0)
    ((measurable_of_countable (fun n : ℤ => if n = m then (τ^m.natAbs)⁻¹ else 0)).comp
      (measurable_fst.comp measurable_snd))
    (abs_nonneg ((τ^m.natAbs)⁻¹)) fun p => by
      split
      · exact le_rfl
      rw [abs_zero]
      exact abs_nonneg _

theorem slot_apply (τ : ℝ) (m : ℤ) (x : Table.Map (Wide × P)) (u : Wide) (n : ℤ) (p : P) :
    slot τ m x (u,n,p) = (if n = m then (τ^m.natAbs)⁻¹ else 0)*x (u,p) := rfl

theorem slot_sum (hτ : 0 < τ) (m : ℤ) (x : Table.Map (Wide × P)) (u : Wide) (p : P) :
    HasSum (fun n : ℤ => τ^n.natAbs * 1 * slot τ m x (u,n,p)) (x (u,p)) := by
  let f := fun n : ℤ => τ^n.natAbs * 1 * slot τ m x (u,n,p)
  have hs : HasSum f (f m) := hasSum_single m fun n hn => by
    simp only [f,slot_apply,ite_eq_right hn,zero_mul,mul_zero]
  have he : f m = x (u,p) := by
    unfold f
    rw [slot_apply,ite_eq_left rfl,mul_one,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hτ.ne'),one_mul]
  rwa [he] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time.Adjust
end
