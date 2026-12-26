module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Entire
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.ZeroFree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A vanishing first parameter forces the full two-source series to be
a single exponential in the squared amplitude. The second coefficient
already detects a strict departure from this case. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Collision

variable {μ : FieldLaw 2} {A : Source}

theorem series_sq (hm : RegularLaw μ) (ha : Valid A) (t : ℂ) :
    series μ A (t ^ 2) = generator μ A t :=
  (series_hasSum hm ha (t ^ 2)).unique (hasSum_generator hm ha t)

theorem series_zero (hm : RegularLaw μ) (ha : Valid A) : series μ A 0 = 1 := by
  simpa using series_sq hm ha 0

theorem first_pos_iff_series (hm : RegularLaw μ) (ha : Valid A) :
    0 < first μ A ↔ ∃ w : ℂ, series μ A w = 0 := by
  rw [first_pos_iff hm ha]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, (series_sq hm ha t).trans ht⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
    exact ⟨t, (series_sq hm ha t).symm.trans hw⟩

theorem series_of_no_root (hm : RegularLaw μ) (ha : Valid A) (h : ¬ 0 < first μ A) :
    ∀ w, series μ A w = Complex.exp (moment μ [A 0] [A 1] * w) := by
  have hn : ∀ w, series μ A w ≠ 0 :=
    fun w hw => h ((first_pos_iff_series hm ha).mpr ⟨w, hw⟩)
  obtain ⟨a, he⟩ := zeroFree_linear (series_entire hm ha) (series_zero hm ha)
    hn (norm_nonneg _) (series_bound hm ha)
  have ha' : moment μ [A 0] [A 1] = a := by
    simpa [coefficient] using series_exp hm ha he 1
  rw [ha']
  exact he

theorem first_pos_of_strict (hm : RegularLaw μ) (ha : Valid A)
    (h : 2 * coefficient μ A 2 ≠ coefficient μ A 1 ^ 2) : 0 < first μ A := by
  by_contra hn
  have he := series_exp hm ha (series_of_no_root hm ha hn)
  apply h
  rw [he 2, he 1]
  norm_num [Nat.factorial]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
