module

public import UniqueCFT.Analysis.Rigidity.Arc.Coefficient
public import UniqueCFT.Analysis.Rigidity.Arc.Uniformizer
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! A local jet on a formal power series ring admits a lift to a full
one-variable arc. The lift need not annihilate any of the equations.
It is used before reducing modulo a power of the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries UniqueCFT.Rigidity.Arc

variable {k ι : Type} [Field k] [Fintype ι] {n : ℕ}

private theorem jet_ext {φ ψ : MvPowerSeries ι k →ₐ[k] Jet k n}
    (hφ : IsLocalHom φ) (hψ : IsLocalHom ψ) (h : ∀ i, φ (X i) = ψ (X i)) :
    φ = ψ := by
  let e : MvPolynomial ι k →ₐ[k] MvPowerSeries ι k :=
    { MvPolynomial.coeToMvPowerSeries.ringHom with
      commutes' := fun c => MvPolynomial.coe_C c }
  have he : φ.comp e = ψ.comp e := by
    apply MvPolynomial.algHom_ext
    intro i
    change φ ((MvPolynomial.X i : MvPolynomial ι k) : MvPowerSeries ι k) = ψ _
    rw [MvPolynomial.coe_X,h]
    exact congrArg ψ (MvPolynomial.coe_X i).symm
  apply AlgHom.ext
  intro p
  let q := truncFinset k (Jet.box ι n) p
  have ht : ∀ d ∈ Jet.box ι n, coeff d (p-e q) = 0 := by
    intro d hd
    rw [map_sub,sub_eq_zero]
    change coeff d p = coeff d (q : MvPowerSeries ι k)
    rw [MvPolynomial.coeff_coe]
    exact (coeff_truncFinset_of_mem p hd).symm
  have ha := Jet.finite_reading φ hφ _ ht
  have hb := Jet.finite_reading ψ hψ _ ht
  rw [map_sub,sub_eq_zero] at ha hb
  rw [ha,hb]
  exact DFunLike.congr_fun he q

/-- The variables of a jet may be lifted independently. Nilpotence of
their images ensures that all lifted series have zero constant term. -/
theorem lift_jet (φ : MvPowerSeries ι k →ₐ[k] Jet k n) (hl : IsLocalHom φ) :
    ∃ (α : MvPowerSeries ι k →ₐ[k] PowerSeries k) (τ : PowerSeries k →ₐ[k] Jet k n),
      IsLocalHom α ∧ τ.comp α = φ := by
  have hr : ∀ p : PowerSeries k, ∃ c : k, p - algebraMap k (PowerSeries k) c ∈
      maximalIdeal (PowerSeries k) := by
    intro p
    refine ⟨constantCoeff p,?_⟩
    change ¬ IsUnit (p-C (constantCoeff p) : MvPowerSeries Unit k)
    rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
    exact not_isUnit_zero
  let τ := Uniformizer.toJet hr PowerSeries.irreducible_X n
  have hτ : IsLocalHom τ := Uniformizer.local_toJet hr PowerSeries.irreducible_X n
  have hs : Function.Surjective τ :=
    Uniformizer.toJet_surjective hr PowerSeries.irreducible_X n
  choose a ha using fun i => hs (φ (X i))
  have hz (i : ι) : constantCoeff (a i) = 0 := by
    by_contra hn
    have hu : IsUnit (a i) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    have hv := hu.map τ
    rw [ha] at hv
    exact (isUnit_constantCoeff _ (isUnit_of_map_unit φ _ hv)).ne_zero (constantCoeff_X i)
  have he := hasSubst_of_constantCoeff_zero hz
  let α : MvPowerSeries ι k →ₐ[k] PowerSeries k := substAlgHom he
  have hα : IsLocalHom α := by
    refine ⟨fun p hp => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    intro h
    have hc : constantCoeff (α p) = 0 := by
      unfold α
      rw [substAlgHom_apply]
      exact constantCoeff_subst_eq_zero he hz h
    exact (isUnit_constantCoeff _ hp).ne_zero hc
  refine ⟨α,τ,hα,jet_ext ⟨fun p hp =>
    isUnit_of_map_unit α p (isUnit_of_map_unit τ _ hp)⟩ hl ?_⟩
  intro i
  rw [AlgHom.comp_apply,show α (X i) = a i from substAlgHom_X he i,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
