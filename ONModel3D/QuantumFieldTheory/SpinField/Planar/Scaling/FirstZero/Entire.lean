module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Leading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Hurwitz
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Expansion
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The finite products keep every root on the imaginary axis. Local
uniform convergence transfers that restriction to the field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Filter
open scoped Topology

variable {μ : FieldLaw 2} {A : Source}

theorem generator_entire (hm : RegularLaw μ) (ha : Valid A) :
    Differentiable ℂ (generator μ A) :=
  differentiableOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr (finite_tendsto hm ha)).differentiableOn
    (Eventually.of_forall fun k => (finite_entire hm ha k).differentiableOn) isOpen_univ)

theorem generator_axis (hm : RegularLaw μ) (ha : Valid A) (t : ℂ)
    (ht : generator μ A t = 0) : t.re = 0 := by
  by_contra hn
  have hu : {z : ℂ | z.re ≠ 0} ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt.eventually_ne hn
  obtain ⟨k, z, hz, he⟩ := (Hurwitz.near (finite_tendsto hm ha)
    (Eventually.of_forall (finite_entire hm ha)) (generator_entire hm ha)
    (by simp) ht hu).exists
  exact hz (finite_axis hm ha k z he)

theorem generator_neg (hm : RegularLaw μ) (ha : Valid A) (t : ℂ) :
    generator μ A (-t) = generator μ A t := by
  have hs := hasSum_generator hm ha (-t)
  rw [neg_sq] at hs
  exact hs.unique (hasSum_generator hm ha t)

theorem first_pos_iff (hm : RegularLaw μ) (ha : Valid A) :
    0 < first μ A ↔ ∃ t : ℂ, generator μ A t = 0 := by
  have hc := (continuous_generator hm ha).continuousAt (x := 0)
  have h0 : generator μ A 0 ≠ 0 := by simp
  rw [first_eq_leading]
  constructor
  · intro h
    obtain ⟨u, _, hz⟩ := (leading_pos_iff hc h0).mp h
    exact ⟨_, hz⟩
  rintro ⟨t, ht⟩
  have hr := generator_axis hm ha t ht
  rcases lt_trichotomy t.im 0 with h | h | h
  · have he : (-t).re = 0 := by simp [hr]
    have hi : 0 < (-t).im := by simp [h]
    exact (pow_pos (inv_pos.mpr hi) 2).trans_le
      (inv_sq_le_leading hc h0 he hi ((generator_neg hm ha t).trans ht))
  · have et : t = 0 := Complex.ext hr h
    exact (h0 (et ▸ ht)).elim
  · exact (pow_pos (inv_pos.mpr h) 2).trans_le (inv_sq_le_leading hc h0 hr h ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
