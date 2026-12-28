module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Parameter
public import UniqueCFT.Analysis.Rigidity.Arc.CurveBranch
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! A complex formal curve through a specified closed point can
distinguish any function nonzero on a branch through that point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe

open IsLocalRing UniqueCFT.Rigidity.Arc

variable {R : Type} [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]

private theorem at_point [IsDomain R] (a : R →ₐ[ℂ] ℂ) {q : R} (hq : q ≠ 0) :
    ∃ φ : R →ₐ[ℂ] PowerSeries ℂ, (∀ x, PowerSeries.constantCoeff (φ x) = a x) ∧ φ q ≠ 0 := by
  by_cases h : a q = 0
  case neg =>
    let φ : R →ₐ[ℂ] PowerSeries ℂ := (Algebra.ofId ℂ (PowerSeries ℂ)).comp a
    have he (x : R) : PowerSeries.constantCoeff (φ x) = a x :=
      PowerSeries.constantCoeff_C _
    refine ⟨φ,he,fun hz => h ?_⟩
    rw [← he,hz,map_zero]
  let M := RingHom.ker a
  have : M.IsMaximal := RingHom.ker_isMaximal_of_surjective a
    (fun c => ⟨algebraMap ℂ R c,a.commutes c⟩)
  let A := Localization.AtPrime M
  let u := IsScalarTower.toAlgHom ℂ R A
  have : IsDomain A := IsLocalization.isDomain_of_atPrime A M
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing M.primeCompl A inferInstance
  have hi : Function.Injective u := IsLocalization.injective A M.primeCompl_le_nonZeroDivisors
  have hc (x : R) : u x - algebraMap ℂ A (a x) ∈ maximalIdeal A := by
    rw [← u.commutes,← map_sub]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff A M _).mpr
    change a (x - algebraMap ℂ R (a x)) = 0
    rw [map_sub,a.commutes]
    exact sub_self _
  have hr (x : A) : ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A := by
    obtain ⟨y,hy⟩ := M.algebraMap_residueField_surjective (residue A x)
    rw [IsScalarTower.algebraMap_apply R A M.ResidueField] at hy
    have he : residue A (u y) = residue A x := hy
    have hm := hc y
    rw [← residue_eq_zero_iff,map_sub,he] at hm
    exact ⟨a y,(residue_eq_zero_iff _).mp (by rw [map_sub]; exact hm)⟩
  have hn : ¬ IsUnit (u q) := (IsLocalization.AtPrime.to_map_mem_maximal_iff A M q).mpr h
  obtain ⟨B,b,c,d,v,f,hf,hq',_,hs⟩ := curve_branch hr ((map_ne_zero_iff u hi).mpr hq) hn
  obtain ⟨ψ,hψ,hj⟩ := parameter hs
  let φ := ψ.comp (f.comp u)
  refine ⟨φ,fun x => ?_,(map_ne_zero_iff ψ hj).mpr hq'⟩
  have ht : ¬ IsUnit (ψ (f (u x - algebraMap ℂ A (a x)))) :=
    fun he => hc x (isUnit_of_map_unit f _ (isUnit_of_map_unit ψ _ he))
  rw [map_sub,f.commutes,map_sub,ψ.commutes,PowerSeries.isUnit_iff_constantCoeff,
    map_sub,← PowerSeries.C_eq_algebraMap,PowerSeries.constantCoeff_C,
    isUnit_iff_ne_zero,not_not,sub_eq_zero] at ht
  exact ht

theorem curve_through (a : R →ₐ[ℂ] ℂ) {P : Ideal R} [P.IsPrime]
    (hp : P ≤ RingHom.ker a) {q : R} (hq : q ∉ P) :
    ∃ φ : R →ₐ[ℂ] PowerSeries ℂ, (∀ x, PowerSeries.constantCoeff (φ x) = a x) ∧
      P ≤ RingHom.ker φ ∧ φ q ≠ 0 := by
  let b := Ideal.Quotient.liftₐ P a (fun _ h => hp h)
  let u := Ideal.Quotient.mkₐ ℂ P
  obtain ⟨φ,hc,hn⟩ := at_point b (q := u q) (fun he => hq (Ideal.Quotient.eq_zero_iff_mem.mp he))
  refine ⟨φ.comp u,fun x => hc (u x),?_,hn⟩
  intro x hx
  change φ (u x) = 0
  rw [show u x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe
end
