module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Operator
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The one-step positive form on the completion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical.Vacuum
open scoped Topology InnerProductSpace ComplexConjugate


namespace Descent

variable {X : Type*} {K : Gram X} (hK : Bounded K) (A : Move K)

theorem op_lift (f : X →₀ ℂ) :
    op hK A (K.lift f) = K.lift (Gram.shift A.f f) := by
  have h := K.action_lift A.adjoint (K.lift.rangeRestrict f) (f := f) rfl
  exact (op_domain hK A (K.lift.rangeRestrict f)).trans h

theorem op_pair (f g : X →₀ ℂ) :
    ⟪op hK A (K.lift f), K.lift g⟫_ℂ =
      gramForm (fun x y => K.pair (A.f x) y) f g := by
  rw [op_lift, K.inner_lift]
  unfold gramForm
  change (Finsupp.mapDomain A.f f).sum
    (fun u c => g.sum fun v d => conj c * d * K.pair u v) = _
  exact Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [map_add, add_mul, Finsupp.sum_add])

theorem op_star : star (op hK A) = op hK A.dual := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (op_adjoint hK A.dual)).symm

theorem op_positive (hs : A.dual = A)
    (hp : ∀ f, 0 ≤ (gramForm (fun x y => K.pair (A.f x) y) f f).re) :
    (op hK A).IsPositive := by
  refine ⟨?_, fun x => ?_⟩
  · intro x y
    simpa only [hs] using! op_adjoint hK A x y
  change 0 ≤ (⟪op hK A x,x⟫_ℂ).re
  refine K.dense_lift.induction_on x ?_ (fun f => ?_)
  · exact isClosed_le continuous_const
      (Complex.continuous_re.comp ((op hK A).continuous.inner continuous_id))
  rw [op_pair]
  exact hp _

end Descent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
