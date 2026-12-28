module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Polarization
public import MaximalCorrelation.ReflectedDifference

/-! Interpolation of the relative translation of two separated groups of observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open QFTInfra.LatticeMaximalCorrelation MeasureTheory

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ] {A B : Set Site} {d p : ℤ} {F G : Configuration S → ℝ}

omit [IsProbabilityMeasure μ] in
theorem invariant {T : Configuration S → Configuration S} (hT : MeasurePreserving T μ μ)
    {X : Configuration S → ℝ} (hX : Measurable X) :
    (∫ ω, X (T ω) ∂μ) = ∫ ω, X ω ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable hX.aestronglyMeasurable, hT.map_eq]

omit [IsProbabilityMeasure μ] in
private theorem square (hμ : IsReflectionPositiveState μ) (hG : IsLocalL2 μ B G)
    (d p : ℤ) :
    reflect n μ d (n.reflect (d - p) G) (n.reflect (d - p) G) =
      reflect n μ (d - 2 * p) G G := by
  unfold reflect
  have hm : Measurable (fun ω => G ω * G (ω ∘ n.mirror (d - 2 * p))) :=
    hG.measurable.mul (hG.measurable.comp (n.mirror_preserving hμ _).measurable)
  rw [← invariant (n.mirror_preserving hμ (d - p)) hm]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  apply congrArg (G (ω ∘ n.mirror (d - p)) * ·)
  apply congrArg G
  funext x
  simp only [Function.comp_apply, n.mirror_comp, show d - (d - p) = p by ring,
    show d - p - (d - 2 * p) = p by ring]

omit [IsProbabilityMeasure μ] in
private theorem shift (hμ : IsReflectionPositiveState μ) (hF : IsLocalL2 μ A F)
    (hG : IsLocalL2 μ B G) (d p j : ℤ) :
    reflect n μ (d - j) F (n.reflect (d - p) G) =
      ∫ ω, F (translate ((j - p) • n.v) ω) * G ω ∂μ := by
  have hm : Measurable (fun ω => F (translate ((j - p) • n.v) ω) * G ω) :=
    (hF.measurable.comp (hμ.stationary _).measurable).mul hG.measurable
  rw [← invariant (hμ.stationary ((p - j) • n.v)) hm]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  apply congrArg₂ (· * ·)
  · apply congrArg F
    funext x
    simp only [translate, ← add_assoc, ← add_smul, show p - j + (j - p) = 0 by ring,
      zero_smul, zero_add]
  · apply congrArg G
    funext x
    simp only [Function.comp_apply, n.mirror_comp, show d - j - (d - p) = p - j by ring,
      translate]

private theorem pos {a R : ℝ} (ha : 0 < a) (hR : R ≤ p * a) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) : 0 < ((p : ℂ) + z / (a : ℂ)).re := by
  rw [Complex.add_re, Complex.intCast_re, Complex.div_ofReal_re]
  have h : -z.re < R := (neg_le_abs _).trans_lt
    ((Complex.abs_re_le_norm z).trans_lt (by simpa [Metric.mem_ball] using hz))
  rw [← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ ha]
  linarith

/-- The disk of physical radius `R` interpolates every integral translation
of the high block that remains in this disk. The bounding mirrors are both
inside the available gap, and their separation is `2 * p`. -/
theorem translate_disk (hμ : IsReflectionPositiveState μ)
    (hA : A.Finite) (hB : B.Finite) (hAs : A ⊆ {x | d ≤ n.ht x})
    (hBs : B ⊆ {x | n.ht x ≤ d - 2 * p}) (hF : IsLocalL2 μ A F)
    (hG : IsLocalL2 μ B G) {a R : ℝ} (ha : 0 < a) (hR : R ≤ p * a) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball 0 R,
        ‖H z‖ ≤ (reflect n μ d F F + reflect n μ (d - 2 * p) G G) / 2) ∧
      ∀ i : ℤ, |(i : ℝ) * a| < R →
        H (((i : ℝ) * a : ℝ) : ℂ) = ((∫ ω, F (translate (i • n.v) ω) * G ω ∂μ : ℝ) : ℂ) := by
  have hBs' : n.mirror (d - p) '' B ⊆ {x | d ≤ n.ht x} := by
    rintro _ ⟨x, hx, rfl⟩
    change d ≤ n.ht (n.mirror (d - p) x)
    rw [n.ht_mirror]
    have hh : n.ht x ≤ d - 2 * p := hBs hx
    omega
  obtain ⟨P, hP, bP, eP⟩ := mixed n hμ hA (hB.image _) hAs hBs' hF
    (hG.pullback (n.mirror_preserving hμ (d - p)))
  refine ⟨fun z => P ((p : ℂ) + z / (a : ℂ)), ?_, ?_, ?_⟩
  · intro z hz
    exact ((hP _ (pos ha hR hz)).comp z
      ((differentiableAt_const _).add (differentiableAt_id.div_const _))).differentiableWithinAt
  · intro z hz
    have hb := bP _ (pos ha hR hz)
    change ‖P _‖ ≤ (reflect n μ d F F + reflect n μ d
      (n.reflect (d - p) G) (n.reflect (d - p) G)) / 2 at hb
    rwa [square n hμ hG d p] at hb
  · intro i hi
    have hpi : 0 < p + i := by
      have hmin := (abs_lt.mp hi).1
      have h : 0 < ((p : ℝ) + i) * a := by rw [add_mul]; linarith
      exact_mod_cast pos_of_mul_pos_left h ha.le
    let j := (p + i).toNat
    have hj : (j : ℤ) = p + i := Int.toNat_of_nonneg hpi.le
    have hej : (p : ℂ) + ((i : ℝ) * a : ℝ) / (a : ℂ) = (j : ℂ) := by
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      rw [Complex.ofReal_mul, mul_div_cancel_right₀ _ ha', Complex.ofReal_intCast]
      exact_mod_cast hj.symm
    dsimp only
    rw [hej, eP j (by omega)]
    have hs := shift n hμ hF hG d p (j : ℤ)
    rw [show (j : ℤ) - p = i by omega] at hs
    exact congrArg Complex.ofReal hs

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
