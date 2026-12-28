module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Isolation
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Integrate an arbitrary formal velocity at a given centered arc.
A nonzero velocity produces distinct nearby arcs after a substitution
of sufficiently high order in the second parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open PowerSeries Selection.Terminal Selection.Projection

variable {ι : Type} [Fintype ι]

theorem surface (a : Arc ι) (ha : IsLocalHom a) (p : ι → Plane)
    (hp : ∀ i, constantCoeff (p i) = a (MvPowerSeries.X i)) :
    ∃ A : Surface ι, (∀ x, constantCoeff (A x) = a x) ∧
      ∀ i, A (MvPowerSeries.X i) = p i := by
  let e := MvPowerSeries.optionEquivLeft Unit ℂ
  let u (i : ι) := e.symm (p i)
  have hz (i) : MvPowerSeries.constantCoeff (u i) = 0 := by
    by_contra hn
    have h := (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)).map e
    unfold u at h
    rw [AlgEquiv.apply_symm_apply,PowerSeries.isUnit_iff_constantCoeff,hp] at h
    have hi := isUnit_of_map_unit a _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff,MvPowerSeries.constantCoeff_X] at hi
    exact not_isUnit_zero hi
  let A := e.toAlgHom.comp (MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hz))
  have hA (i) : A (MvPowerSeries.X i) = p i := by
    unfold A
    rw [AlgHom.comp_apply,MvPowerSeries.substAlgHom_X]
    exact e.apply_symm_apply (p i)
  refine ⟨A,fun x => ?_,hA⟩
  let f : Plane →ₐ[ℂ] Series :=
    { constantCoeff with commutes' := fun c => constantCoeff_C (algebraMap ℂ Series c) }
  have he := Ramification.congruence (f.comp A) a ⊥
    (fun i => Ideal.mem_bot.mpr (sub_eq_zero.mpr (show constantCoeff (A (MvPowerSeries.X i)) = _
      by rw [hA,hp]))) x
  exact sub_eq_zero.mp (Ideal.mem_bot.mp he)

theorem primitive (c : Series) (v : Plane) :
    ∃ p : Plane, constantCoeff p = c ∧ derivative p = v := by
  let u : ℕ → Series
    | 0 => c
    | n+1 => C ((n:ℂ)+1)⁻¹ * coeff n v
  refine ⟨PowerSeries.mk u,constantCoeff_mk,?_⟩
  ext n
  rw [coeff_derivative,coeff_mk,show u (n+1) = C ((n:ℂ)+1)⁻¹ * coeff n v from rfl]
  rw [mul_right_comm,show (n:Series)+1 = C ((n:ℂ)+1) by rw [map_add,map_natCast,map_one],
    ← map_mul,inv_mul_cancel₀,map_one,one_mul]
  rw [← Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem surface_velocity (a : Arc ι) (ha : IsLocalHom a) (v : ι → Plane) :
    ∃ A : Surface ι, (∀ x, constantCoeff (A x) = a x) ∧
      ∀ i, derivative (A (MvPowerSeries.X i)) = v i := by
  choose p hp hd using fun i => primitive (a (MvPowerSeries.X i)) (v i)
  obtain ⟨A,hA,h⟩ := surface a ha p hp
  exact ⟨A,hA,fun i => by rw [h,hd]⟩

theorem diagonal_close (N : ℕ) (c : ℂ) (x : Plane) :
    (X : Series)^(N+1) ∣ diagonal N c x - constantCoeff x := by
  have h := map_dvd (diagonal N c) (X_dvd_iff.mpr
    (show constantCoeff (x-C (constantCoeff x)) = 0 by rw [map_sub,constantCoeff_C,sub_self]))
  rw [map_sub,diagonal_X,diagonal_C] at h
  exact (dvd_mul_left _ _).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank
end
