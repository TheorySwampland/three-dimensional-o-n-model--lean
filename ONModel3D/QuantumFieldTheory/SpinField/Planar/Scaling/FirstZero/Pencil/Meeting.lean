module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Meeting.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Path

/-! A right-hand interval of source variations supplies common zeros
converging to the original first root. For the pencil the second
coordinate is the increment times the root. For the radial derivatives
the ray already contains this factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch Filter
open scoped Topology

private theorem meets_right {F G : Family} {w u : ℝ → ℂ} {z : ℂ}
    (hw : Tendsto w (𝓝[>] 0) (𝓝 z)) (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ t in 𝓝[>] 0, u t ≠ 0 ∧ F (w t,u t) = 0 ∧ G (w t,u t) = 0) :
    Meets F G z := by
  obtain ⟨t,ht,hz⟩ := exists_seq_forall_of_frequently he.frequently
  exact ⟨w ∘ t, u ∘ t, hw.comp ht, hu.comp ht, hz⟩

private theorem real_right : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

variable {μ η : FieldLaw 2} {A B : Source} {f g : RealTest}

theorem meet_position (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
    (hp : 0 < first μ A) (hn : RegularLaw η) (hb : Valid B) (hg : Window g)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), first μ (vary A f t) = first η (vary B g t)) :
    Meets (value (coeff μ A f)) (value (coeff η B g)) (position μ A) := by
  have hw := position_vary_tendsto hm ha hf hp
  have hu := real_right.mul hw
  rw [zero_mul] at hu
  refine meets_right hw hu ?_
  filter_upwards [self_mem_nhdsWithin, he, (first_vary_tendsto hm ha hf).eventually_const_lt hp]
    with t ht heq hp'
  change 0 < t at ht
  have hw' : position μ (vary A f t) = position η (vary B g t) := by
    rw [position, position, heq]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (position_ne hp'),
    value_at_position hm ha hf ht.le hp', ?_⟩
  rw [hw']
  exact value_at_position hn hb hg ht.le (hp'.trans_eq heq)

theorem meet_jet (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
    (hp : 0 < first μ A) {m : ℕ}
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), m < multiplicity μ (vary A f t)) :
    Meets (jet m (ray (value (coeff μ A f)))) (jet (m-1) (ray (value (coeff μ A f))))
      (position μ A) := by
  refine meets_right (position_vary_tendsto hm ha hf hp) real_right ?_
  filter_upwards [self_mem_nhdsWithin, he, (first_vary_tendsto hm ha hf).eventually_const_lt hp]
    with t ht hm' hp'
  change 0 < t at ht
  exact ⟨Complex.ofReal_ne_zero.mpr ht.ne', jet_ray_zero hm ha hf ht.le hp' hm',
    jet_ray_zero hm ha hf ht.le hp' ((Nat.sub_le m 1).trans_lt hm')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
