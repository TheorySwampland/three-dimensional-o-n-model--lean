module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Replacement

/-! The maximal-ideal factor in the replacement error supplies the
extra coefficient of drift at a finite stationary contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open IsLocalRing PowerSeries Terminal UniqueCFT.Rigidity.Arc

variable {ι κ : Type} {a : Terminal.Arc ι}
    {F f : ι → MvPowerSeries ι ℂ} {h : κ → MvPowerSeries ι ℂ}

theorem replacement (ha : IsLocalHom a) (hint : ∀ j, Dependent F (h j))
    (hmod : ∀ i, F i - f i ∈ maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range h))
    {m : ℕ} (hz : ∀ i, ∀ k < m, coeff k (a (f i)) = 0) :
    ∀ i, ∀ k ≤ m, coeff k (a (F i)) = coeff k (a (f i)) := by
  have hl : IsLocalHom a.toRingHom := ⟨ha.map_nonunit⟩
  have hh := map_le_of_replacement a.toRingHom hl hint hmod
  have hs : Ideal.map a.toRingHom (Ideal.span (Set.range f)) ≤ Ideal.span {X ^ m} := by
    refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr (hz i))
  intro i k hk
  have ht : a (F i - f i) ∈ Ideal.span {X ^ (m+1)} := by
    have he := Ideal.mem_map_of_mem a.toRingHom (hmod i)
    rw [Ideal.map_mul] at he
    rw [pow_succ', ← Ideal.span_singleton_mul_span_singleton, ← maximalIdeal_eq_span_X]
    exact Ideal.mul_mono (map_maximalIdeal_le a.toRingHom) (hh.trans hs) he
  have hu := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp ht) k (Nat.lt_succ_of_le hk)
  rw [map_sub, map_sub] at hu
  exact sub_eq_zero.mp hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
