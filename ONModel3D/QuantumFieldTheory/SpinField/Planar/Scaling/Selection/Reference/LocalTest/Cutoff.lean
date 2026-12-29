module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder

/-! All local truncations have finite moments and uniform remainder bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory
variable {f : Hilbert q}
variable (hk : K.push q = q)

theorem local_moment (S : Finset Site) (f : Hilbert q) (p : ℕ) :
    MemLp ((source hk).localize S f) p q.toMeasure := by
  rw [Sample.localize_apply,Sample.projection]
  by_cases hp : p = 0
  · rw [hp,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact (Lp.memLp _).aestronglyMeasurable
  rw [MemLp, table_moment q S _ p (by omega)]
  exact ENNReal.ofReal_lt_top

theorem local_lp (S : Finset Site) (p : ℕ) (hp : 1 ≤ p) (hf : MemLp f p q.toMeasure) :
    lpNorm ((source hk).localize S f) p q.toMeasure ≤ lpNorm f p q.toMeasure :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (localize_moment hk S f p hp)

theorem error_moment {p : ℕ} (hf : MemLp f p q.toMeasure) (n : ℕ) :
    MemLp (error hk n f) p q.toMeasure :=
  (hf.sub (local_moment hk (cubes.box n) f p)).ae_eq (Lp.coeFn_sub _ _).symm

theorem error_lp {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f p q.toMeasure) (n : ℕ) :
    lpNorm (error hk n f) p q.toMeasure ≤ 2 * lpNorm f p q.toMeasure := by
  rw [error,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub f ((source hk).localize (cubes.box n) f)),
    toReal_eLpNorm,two_mul]
  exact (lpNorm_sub_le hf (by exact_mod_cast hp)).trans
    (add_le_add le_rfl (local_lp hk _ _ hp hf))

theorem local_four (S : Finset Site) (f : Hilbert q) :
    MemLp ((source hk).localize S f) 4 q.toMeasure := by
  exact_mod_cast local_moment hk S f 4

theorem error_four (hf : MemLp f 4 q.toMeasure) (n : ℕ) :
    MemLp (error hk n f) 4 q.toMeasure := by
  exact (hf.sub (local_four hk (cubes.box n) f)).ae_eq (Lp.coeFn_sub _ _).symm

theorem error_four_lp (hf : MemLp f 4 q.toMeasure) (n : ℕ) :
    lpNorm (error hk n f) 4 q.toMeasure ≤ 2 * lpNorm f 4 q.toMeasure := by
  have hu : MemLp f (↑(4:ℕ)) q.toMeasure := by exact_mod_cast hf
  simpa using error_lp hk (p := 4) (by decide) hu n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
