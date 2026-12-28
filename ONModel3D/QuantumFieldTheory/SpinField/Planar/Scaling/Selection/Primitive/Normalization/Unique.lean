module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Distinguished
public import UniqueCFT.Analysis.Rigidity.Approx.Regular
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! Unique factorization and normality for a finite complex formal
power series ring. A triangular change of variables allows the last
variable to be treated by Weierstrass preparation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open MvPowerSeries IsLocalRing UniqueCFT.Rigidity.Approx

private theorem step (β : Type) [Finite β]
    (h : UniqueFactorizationMonoid (MvPowerSeries β ℂ)) :
    UniqueFactorizationMonoid (MvPowerSeries (Option β) ℂ) := by
  have : IsDomain (MvPowerSeries β ℂ) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries (Option β) ℂ) := NoZeroDivisors.to_isDomain _
  have : IsAdicComplete (maximalIdeal (MvPowerSeries β ℂ)) (MvPowerSeries β ℂ) :=
    formal_complete β ℂ
  refine { irreducible_iff_prime := fun {x} => ⟨fun hi => ?_,Prime.irreducible⟩ }
  obtain ⟨m,p,u,hp,hu,he⟩ := prepare_nonzero hi.ne_zero
  let f := (shear m).trans (optionEquivLeft β ℂ)
  have ha : Associated (f x) (p : PowerSeries (MvPowerSeries β ℂ)) := by
    change Associated (optionEquivLeft β ℂ (shear m x)) _
    rw [he,map_mul,fromPoly,AlgEquiv.apply_symm_apply]
    exact associated_unit_mul_left _ _ (hu.map _)
  exact (MulEquiv.prime_iff f).mp (ha.prime_iff.mpr
    (prime hp (ha.irreducible_iff.mp ((MulEquiv.irreducible_iff f).mpr hi))))

theorem unique (β : Type) [Finite β] : UniqueFactorizationMonoid (MvPowerSeries β ℂ) := by
  refine Finite.induction_empty_option (P := fun U =>
    UniqueFactorizationMonoid (MvPowerSeries U ℂ)) ?_ ?_ ?_ β
  · intro V W e h
    exact (renameEquiv ℂ e).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid h
  · exact (isEmptyEquiv _ ℂ).symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  intro V hV h
  exact step V h

theorem integrally_closed (β : Type) [Finite β] : IsIntegrallyClosed (MvPowerSeries β ℂ) := by
  have : IsDomain (MvPowerSeries β ℂ) := NoZeroDivisors.to_isDomain _
  have := unique β
  infer_instance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
