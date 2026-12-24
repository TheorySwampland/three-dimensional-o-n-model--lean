module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Coupled

/-! The covariance kernel of an observable supported on a mirror plane.
Weighted by a tangential bump, its density has the moments of a finite
measure on the unit interval in the normal character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState
  translate covariance_comp)
open scoped ComplexConjugate

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {O : Configuration S → ℝ} {A : Set Site}

/-- Covariance of an observable with its translate. -/
def autocov (μ : Measure (Configuration S)) (O : Configuration S → ℝ) (x : Site) : ℝ :=
  covariance O (O ∘ translate x) μ

omit [MeasurableSpace S] in
theorem translate_translate (a b : Site) (ω : Configuration S) :
    translate b (translate a ω) = translate (a + b) ω := by
  funext x
  change ω (a + (b + x)) = ω (a + b + x)
  rw [add_assoc]

theorem covariance_translate (hμ : IsReflectionPositiveState μ) (hO : MemLp O 2 μ) (a b : Site) :
    covariance (O ∘ translate a) (O ∘ translate b) μ = autocov μ O (b - a) := by
  rw [autocov,← covariance_comp (hμ.stationary a) hO
    (hO.comp_measurePreserving (hμ.stationary (b - a)))]
  congr 1
  funext ω
  simp only [Function.comp_apply,translate_translate,add_sub_cancel]

theorem autocov_neg (hμ : IsReflectionPositiveState μ) (hO : MemLp O 2 μ) (x : Site) :
    autocov μ O (-x) = autocov μ O x := by
  rw [← zero_sub,← covariance_translate hμ hO,covariance_comm,covariance_translate hμ hO,sub_zero]

/-- The mirror carries a translated plane observable to another translate. -/
theorem mirror_translate {F : Frame} (h0 : ∀ y ∈ A, F.normal.ht y = 0) (hO : IsLocalL2 μ A O)
    {z : Site} (hz : F.normal.ht z = 0) (j : ℕ) (ω : Configuration S) :
    O (translate z (ω ∘ F.normal.mirror (0 - j))) = O (translate (z - j • F.normal.v) ω) := by
  refine hO.dependsOn fun y hy => congrArg ω ?_
  rw [QFTInfra.LatticeMaximalCorrelation.Normal.mirror,map_add,hz,h0 y hy,add_zero,sub_zero,
    zero_sub,neg_smul,natCast_zsmul]
  abel

theorem local_translate {F : Frame} (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (h0 : ∀ y ∈ A, 0 ≤ F.normal.ht y) (hO : IsLocalL2 μ A O) {z : Site}
    (hz : 0 ≤ F.normal.ht z) : ∃ B : Set Site, B.Finite ∧ B ⊆ {y | 0 ≤ F.normal.ht y} ∧
      IsLocalL2 μ B (O ∘ translate z) := by
  refine ⟨(z + ·) '' A,hA.image _,?_,hO.pullback (θ := (z + ·)) (hμ.stationary z)⟩
  rintro _ ⟨y,hy,rfl⟩
  change 0 ≤ F.normal.ht (z + y)
  rw [map_add]
  exact add_nonneg hz (h0 y hy)

theorem coupled_layer (F : Frame) (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (h0 : ∀ y ∈ A, F.normal.ht y = 0) (hO : IsLocalL2 μ A O) :
    Coupled F μ (autocov μ O) 0 (fun z => O ∘ translate z) (fun z => O ∘ translate z) where
  left z hz := local_translate hμ hA (fun y hy => (h0 y hy).ge) hO hz.ge
  right z hz := local_translate hμ hA (fun y hy => (h0 y hy).ge) hO hz.ge
  cross z z' hz hz' j := by
    have he : (fun ω : Configuration S => (O ∘ translate z') (ω ∘ F.normal.mirror (0 - j))) =
        O ∘ translate (z' - j • F.normal.v) := funext fun ω => mirror_translate h0 hO hz' j ω
    rw [he,covariance_translate hμ hO.memLp,← autocov_neg hμ hO.memLp]
    congr 1
    abel

/-- The weighted density is a moment sequence in the normal character. -/
theorem layer_moments [IsFiniteMeasure μ] {F : Frame} {c : Site → ℝ} {G : Torus → ℝ}
    {X : Site → Configuration S → ℝ} (hμ : IsReflectionPositiveState μ)
    (h : Coupled F μ c 0 X X) (hG : Density c G) (N : ℕ) (u : Torus) :
    ∃ m : FiniteMeasure (Set.Icc (0:ℝ) 1), ∀ j : ℕ,
      (∫ t, wave F.normal.v t ^ j * ((F.bump N (t - u) * G t : ℝ) : ℂ) ∂haar) =
        ((∫ s, (s:ℝ) ^ j ∂(m : Measure (Set.Icc (0:ℝ) 1)) : ℝ) : ℂ) := by
  let g (p : ℕ × ℕ) : ℂ := (Frame.weight N p : ℂ) * conj (wave (F.site p) u)
  let P := combine F N (fun p => (g p).re) X
  let Q := combine F N (fun p => (g p).im) X
  obtain ⟨A,hA,hA0,hP⟩ := combine_local h.left N fun p => (g p).re
  obtain ⟨B,hB,hB0,hQ⟩ := combine_local h.left N fun p => (g p).im
  obtain ⟨m₁,h₁⟩ := pair_moments F.normal hμ hA hA0 hP
  obtain ⟨m₂,h₂⟩ := pair_moments F.normal hμ hB hB0 hQ
  have hi (m : FiniteMeasure (Set.Icc (0:ℝ) 1)) (j : ℕ) :
      Integrable (fun s : Set.Icc (0:ℝ) 1 => (s:ℝ) ^ j) (m : Measure (Set.Icc (0:ℝ) 1)) :=
    ((continuous_subtypeVal.pow j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  refine ⟨m₁ + m₂,fun j => ?_⟩
  rw [FiniteMeasure.toMeasure_add,integral_add_measure (hi _ j) (hi _ j),h₁,h₂]
  simp only [← wave_nsmul,F.bump_sub]
  rw [hG.quadratic]
  change ∑ p ∈ Frame.index N, ∑ q ∈ Frame.index N, g p * conj (g q) * _ = _
  rw [sum_complex]
  have hz (f f' : ℕ × ℕ → ℝ) := h.pair_combine hμ N f f' j
  simp only [zero_add] at hz
  rw [← hz,← hz,← hz,← hz,F.normal.pair_comm hμ 0 hQ.memLp hP.memLp,sub_self,mul_zero,add_zero,
    ← Complex.ofReal_add]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
