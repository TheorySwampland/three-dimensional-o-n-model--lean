module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Character
public import UniqueCFT.Analysis.Rigidity.Arc.Reading

/-! Once two readings of the magnetic ratio agree, so do their
readings of every lifted scalar function, in particular all lengths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open MvPowerSeries IsLocalRing
open Letter.Period.Magnetic.Short
open UniqueCFT.Rigidity.Arc (read_box)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (maximal_series)

variable {ι R J : Type} [CommRing R] [CommRing J] [Algebra ℝ R] [Algebra ℝ J]
    {φ ψ : R →ₐ[ℝ] J} {a : MvPowerSeries ι ℝ →ₐ[ℝ] R} {M : ℕ}

theorem scalar (ha : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker a.toRingHom)
    {t : MvPowerSeries ι ℝ} (h : φ (a t) = ψ (a t)) (f : ℝ → ℝ) :
    φ (a (Power.lift t f)) = ψ (a (Power.lift t f)) := by
  let g : MvPowerSeries Unit ℝ →ₐ[ℝ] MvPowerSeries ι ℝ :=
    substAlgHom (hasSubst_of_constantCoeff_zero (Power.centered t))
  have hs : (maximalIdeal (MvPowerSeries Unit ℝ)).map g.toRingHom ≤
      maximalIdeal (MvPowerSeries ι ℝ) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change g p ∈ maximalIdeal (MvPowerSeries ι ℝ)
    rw [show g p = subst (Power.change t) p from substAlgHom_apply _ _]
    exact maximal_series.mpr (constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero (Power.centered t)) (Power.centered t) (maximal_series.mp hp))
  have ht : maximalIdeal (MvPowerSeries Unit ℝ)^(M+1) ≤ RingHom.ker (a.comp g).toRingHom := by
    intro p hp
    have hh := Ideal.mem_map_of_mem g.toRingHom hp
    rw [Ideal.map_pow] at hh
    exact ha (Ideal.pow_right_mono hs _ hh)
  have hx (i : Unit) : φ (a (g (X i))) = ψ (a (g (X i))) := by
    rw [show g (X i) = subst (Power.change t) (X i) from substAlgHom_apply _ _,
      subst_X (hasSubst_of_constantCoeff_zero (Power.centered t)),Power.change,map_sub,map_sub,map_sub,h]
    change _ - φ (a (algebraMap ℝ _ _)) = _ - ψ (a (algebraMap ℝ _ _))
    rw [a.commutes,φ.commutes,ψ.commutes]
  suffices ∀ p, φ ((a.comp g) p) = ψ ((a.comp g) p) by
    unfold Power.lift
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero (Power.centered t))]
    exact this _
  intro p
  rw [read_box _ ht]
  simp only [map_sum,map_prod,map_mul,map_pow,φ.commutes,ψ.commutes,AlgHom.comp_apply,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
