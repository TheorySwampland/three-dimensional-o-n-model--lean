module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Finite

/-! Increase the free volume at fixed star strength. The two endpoint
sets are fixed lattice sets in this limit. Only afterwards do we send
the common strength to infinity in the original finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory Filter StatisticalMechanics PhaseDiagram NonGaussian Dipole FixedCenter.Four
open scoped ComplexConjugate Topology

variable {β t : ℝ} {Λ Λ' : Finset Site}

def ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B : Finset Site)
    (a b : Site) (t : ℝ) : ℝ :=
  realPair ν (mark A a t) (mark B b t) / joint ν A B a b t

private theorem weight_subtype (A : Finset ↥Λ) (a : ↥Λ) (t : ℝ) (z : ↥Λ → Circle) :
    weight (A.image Subtype.val) a.val t (phase (Endpoint.spin Λ z)) = weight A a t z := by
  rw [weight, weight, score, score, Finset.sum_image Subtype.val_injective.injOn]
  refine congrArg (fun r => Real.exp (t*r)) <| Finset.sum_congr rfl fun x _ => ?_
  rw [Star.phase_in z x.property, Star.phase_in z a.property]

theorem ratio_finite (hβ : 0 ≤ β) (A B : Finset ↥Λ) (a b : ↥Λ) (t : ℝ) :
    ratio (XY.freeLaw β Λ) (A.image Subtype.val) (B.image Subtype.val) a.val b.val t =
      Patch.ratio (Bridge.freeGraph hβ Λ) A B a b t := by
  let f := fun σ => weight (A.image Subtype.val) a.val t (phase σ) *
    weight (B.image Subtype.val) b.val t (phase σ)
  have hf : Continuous f := ((continuous_weight _ _ _).comp continuous_phase).fun_mul
    ((continuous_weight _ _ _).comp continuous_phase)
  have hc : Continuous fun σ => XY.re (phase σ a.val / phase σ b.val) :=
    XY.continuous_re.comp (((continuous_apply _).comp continuous_phase).div'
      ((continuous_apply _).comp continuous_phase))
  rw [ratio, pair_formula, joint, Star.free_average hβ Λ (hc.fun_mul hf),
    Star.free_average hβ Λ hf, Patch.ratio, Word.integral_law, Word.integral_law]
  simp only [Function.comp_def, f, weight_subtype, Star.phase_in _ a.property,
    Star.phase_in _ b.property]
  rfl

theorem tendsto_ratio (hβ : 0 ≤ β) (A B : Finset Site) (a b : Site) (t : ℝ) :
    Tendsto (fun Ω => ratio (XY.freeLaw β Ω) A B a b t) atTop
      (𝓝 (ratio (XY.freeState β) A B a b t)) := by
  have ht := XY.tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S)
  have hf : Continuous fun σ => weight A a t (phase σ) * weight B b t (phase σ) :=
    ((continuous_weight _ _ _).comp continuous_phase).fun_mul
      ((continuous_weight _ _ _).comp continuous_phase)
  have hc : Continuous fun σ => (mark A a t σ * conj (mark B b t σ)).re :=
    Complex.continuous_re.comp ((continuous_mark A a t).mul
      (Complex.continuous_conj.comp (continuous_mark B b t)))
  exact (((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht).div
    (((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hf⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht)
    (joint_pos _ _ _ _ _ _).ne'

private theorem inclusion_image (hΛ : Λ ⊆ Λ') (A : Finset ↥Λ) :
    (A.map (Patch.inclusion hΛ)).image Subtype.val = A.image Subtype.val := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

theorem ratio_le (hβ : 0 ≤ β) (A B : Finset ↥Λ) (a b : ↥Λ) (ht : 0 ≤ t) :
    Patch.ratio (Bridge.freeGraph hβ Λ) A B a b t ≤
    ratio (XY.freeState β) (A.image Subtype.val) (B.image Subtype.val) a.val b.val t := by
  refine ge_of_tendsto (tendsto_ratio hβ _ _ _ _ t) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω hΩ
  refine (Patch.ratio_mono hβ hΩ A B a b ht).trans_eq ?_
  rw [← ratio_finite, inclusion_image, inclusion_image]
  rfl

/-- A uniform upper estimate on the free-state star ratios bounds the
hard-wired dipole, with the very same constant. -/
theorem patch_le (hβ : 0 ≤ β) {A B : Finset ↥Λ} {a b : ↥Λ}
    (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B) {D : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      ratio (XY.freeState β) (A.image Subtype.val) (B.image Subtype.val) a.val b.val t ≤ D) :
    Patch.τ (Bridge.freeGraph hβ Λ) A B ≤ D :=
  le_of_tendsto (Patch.tendsto_star _ _ _ _ _ ha hb hd)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (ratio_le hβ A B a b ht).trans (h t ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
end
