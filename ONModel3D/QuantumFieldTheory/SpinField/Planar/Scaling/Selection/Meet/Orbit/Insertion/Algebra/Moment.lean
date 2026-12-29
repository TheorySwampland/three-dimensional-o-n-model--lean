module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Definition

/-! Real moment estimates for a finite observation and for the
pointwise product on the common all-moment core. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem moment_nonneg (p : ℕ) (f : regular hk) : 0 ≤ moment p f := lpNorm_nonneg

theorem moment_zero (hk : K.push q = q) (p : ℕ) : moment p (0 : regular hk) = 0 := by
  change lpNorm (0 : Hilbert q) p q.toMeasure = _
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),toReal_eLpNorm,lpNorm_zero]

theorem moment_add {p : ℕ} (hp : 1 ≤ p) (f g : regular hk) :
    moment p (f + g) ≤ moment p f + moment p g := by
  change lpNorm (f.val + g.val) p q.toMeasure ≤ _
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add ..),toReal_eLpNorm]
  exact lpNorm_add_le (regular_moment f p) (by exact_mod_cast hp)

theorem moment_smul (p : ℕ) (c : ℝ) (f : regular hk) :
    moment p (c • f) = ‖c‖ * moment p f := by
  change lpNorm (c • f.val) p q.toMeasure = _
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul ..),toReal_eLpNorm,lpNorm_const_smul]
  rfl

theorem moment_product (p : ℕ) (f g : regular hk) :
    moment p (times f g) ≤ moment (2*p) f * moment (2*p) g := by
  have := doubled p
  have hf := regular_moment f (2*p)
  have hg := regular_moment g (2*p)
  have he : eLpNorm (⇑f.val * ⇑g.val) p q.toMeasure ≤
      eLpNorm f.val (↑(2*p:ℕ)) q.toMeasure * eLpNorm g.val (↑(2*p:ℕ)) q.toMeasure :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  unfold moment
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (times_ae f g),← toReal_eLpNorm,← toReal_eLpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) he

theorem moment_step (e : Estimates hk) (S : Finset Site) (p : ℕ) (f : regular hk) :
    moment p (finite_step e S f) ≤ moment p f := by
  by_cases hp : p = 0
  · subst p
    unfold moment lpNorm
    rw [Nat.cast_zero,eLpNorm_exponent_zero (Lp.memLp _).aestronglyMeasurable,
      eLpNorm_exponent_zero (Lp.memLp _).aestronglyMeasurable]
  exact ENNReal.toReal_mono (regular_moment f p).eLpNorm_ne_top
    (stage_moment hk S f.val p (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
