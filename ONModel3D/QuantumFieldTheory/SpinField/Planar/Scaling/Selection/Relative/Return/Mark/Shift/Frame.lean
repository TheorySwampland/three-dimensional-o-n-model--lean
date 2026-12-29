module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection

/-! Restrict the lifted neutral increment to the original detector
coordinates after applying the full formal derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Module MvPowerSeries IsLocalRing
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read_tail maximal_series)

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ E} {P : Pattern A → MvPowerSeries ι ℝ}
    {q : Letters A} {G : ι → MvPowerSeries ι ℝ}

namespace StationaryCoordinates

variable (s : StationaryCoordinates K b P q G) (M : ℕ)

theorem eval_tail :
    maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker (s.eval M).toRingHom := by
  let a : MvPowerSeries ι ℝ →+* MvPowerSeries ι ℝ := (substAlgHom (hasSubst_of_constantCoeff_zero s.centered)).toRingHom
  let I := maximalIdeal (MvPowerSeries ι ℝ)
  have h : I.map a ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change (substAlgHom (hasSubst_of_constantCoeff_zero s.centered) :
      MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ) f ∈ I
    rw [substAlgHom_apply]
    exact maximal_series.mpr (constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero s.centered) s.centered (maximal_series.mp hf))
  intro f hf
  have hh := Ideal.mem_map_of_mem a hf
  rw [Ideal.map_pow] at hh
  exact read_tail s.drift M (Ideal.pow_right_mono h _ hh)

def marker : Matrix ι ι (Separated.Quotient s.drift M) :=
  (Separated.project s.drift M).toRingHom.mapMatrix (s.centerFrame M 1)

def measured (L : Matrix ι ι (MvPowerSeries ι ℝ)) :
    Matrix ι ι (Separated.Quotient s.drift M) :=
  (Separated.project s.drift M).toRingHom.mapMatrix ((s.eval M).toRingHom.mapMatrix L)

theorem marker_normal :
    (s.marker M).map (Separated.residue s.experiment.zero) = 1 :=
  s.centerFrame_project_base M 1 (map_one _)

theorem marker_step (L : Matrix ι ι (MvPowerSeries ι ℝ))
    (h : ∀ i j, s.eval M (pderiv j (G i)) = s.eval M (L i j)) :
    s.marker M * Separated.differential s.drift M = s.measured M L * s.marker M := by
  let u : Matrix ι ι (QuotientRing ι s.drift M) := (s.eval M).toRingHom.mapMatrix L
  have he : jacobian s.drift M (step G) s.inverse = 1 + u := by
    ext i j
    change _root_.UniqueCFT.Rigidity.Arc.QuotientRing.read s.drift M
      (subst s.inverse (pderiv j (step G i))) = ((1 : Matrix ι ι (QuotientRing ι s.drift M)) + u) i j
    rw [← atRoot_apply s.centered]
    change s.eval M (pderiv j (X i + G i)) =
      ((1 : Matrix ι ι (QuotientRing ι s.drift M)) + u) i j
    rw [map_add,map_add,h,Matrix.add_apply,Matrix.one_apply]
    by_cases hij : i = j
    · subst i
      rw [pderiv_X_self,map_one,ite_eq_left rfl]
      rfl
    rw [pderiv_X_of_ne hij,map_zero,ite_eq_right hij]
    rfl
  exact s.centerFrame_project M (C := 1) (U := u) (by rw [one_mul,mul_one,he])

end StationaryCoordinates
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
