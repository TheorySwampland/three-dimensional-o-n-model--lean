module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic

/-! Transport magnetic words through a limit of real mixed moments. Keep
an arbitrary list of real observations in front of the word. Each complex
insertion can then be expanded into two real insertions at that position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory
open scoped Topology

variable {ι : Type} {L : Filter ι} {X : ι → FieldLaw 2} {μ : FieldLaw 2}

theorem hasProducts_limit (hl : HasFieldLimit L X μ) : HasProducts μ :=
  NonGaussian.Pairing.integrableWords_of_limit hl

theorem hasProducts_index (hl : HasFieldLimit L X μ) (i : ι) : HasProducts (X i) :=
  fun n f => (hl.2 n f).2.1 i

private def Pass (L : Filter ι) (X : ι → FieldLaw 2) (μ : FieldLaw 2) (u : Field 2 → ℂ) : Prop :=
  Integrable u μ.toMeasure ∧ (∀ i, Integrable u (X i).toMeasure) ∧
    Tendsto (fun i => ∫ ω, u ω ∂(X i).toMeasure) L (𝓝 (∫ ω, u ω ∂μ.toMeasure))

private theorem Pass.linear {u v : Field 2 → ℂ} (hu : Pass L X μ u) (hv : Pass L X μ v)
    (c : ℂ) : Pass L X μ (fun ω => u ω + c * v ω) := by
  refine ⟨hu.1.add (hv.1.const_mul c), fun i => (hu.2.1 i).add ((hv.2.1 i).const_mul c), ?_⟩
  simp only [integral_add hu.1 (hv.1.const_mul c),
    integral_add (hu.2.1 _) ((hv.2.1 _).const_mul c), integral_const_mul]
  exact hu.2.2.add (hv.2.2.const_mul c)

private def WithProducts (L : Filter ι) (X : ι → FieldLaw 2) (μ : FieldLaw 2)
    (u : Field 2 → ℂ) : Prop :=
  ∀ n (s : Fin n → SpinTest 2), Pass L X μ (fun ω => (↑(∏ i, ω (s i)) : ℂ) * u ω)

private theorem WithProducts.one (hl : HasFieldLimit L X μ) :
    WithProducts L X μ (fun _ => 1) := by
  intro n s
  obtain ⟨hi, hj, ht⟩ := hl.2 n s
  simp only [mul_one]
  refine ⟨hi.ofReal, fun i => (hj i).ofReal, ?_⟩
  simp only [integral_complex_ofReal]
  exact (Complex.continuous_ofReal.tendsto _).comp ht

private theorem WithProducts.insert {u : Field 2 → ℂ} (h : WithProducts L X μ u)
    (f : RealTest) (c : ℂ) :
    WithProducts L X μ (fun ω =>
      ((ω (componentTest 0 f) : ℂ) + c * ω (componentTest 1 f)) * u ω) := by
  intro n s
  let t (i : Fin (2 : ℕ+)) := (Fin.cons (componentTest i f) s : Fin (n + 1) → SpinTest 2)
  have hw := (h _ (t 0)).linear (h _ (t 1)) c
  convert hw using 1
  funext ω
  simp only [t, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul]
  ring

private theorem withProducts_word (hl : HasFieldLimit L X μ) (f g : List RealTest) :
    WithProducts L X μ (fun ω =>
      (f.map (magnetic ω)).prod * starRingEnd ℂ (g.map (magnetic ω)).prod) := by
  induction f with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    induction g with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      exact WithProducts.one hl
    | cons a g ih =>
      simpa only [List.map_cons, List.prod_cons, magnetic, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I] using ih.insert a (-Complex.I)
  | cons a f ih =>
    simpa only [List.map_cons, List.prod_cons, magnetic, mul_assoc] using ih.insert a Complex.I

private theorem pass_word (hl : HasFieldLimit L X μ) (f g : List RealTest) :
    Pass L X μ (fun ω =>
      (f.map (magnetic ω)).prod * starRingEnd ℂ (g.map (magnetic ω)).prod) := by
  simpa using withProducts_word hl f g 0 Fin.elim0

/-- Arbitrary words are integrable whenever every real mixed product is. -/
theorem integrable_word (h : HasProducts μ) (f g : List RealTest) :
    Integrable (fun ω : Field 2 =>
      (f.map (magnetic ω)).prod * starRingEnd ℂ (g.map (magnetic ω)).prod) μ.toMeasure := by
  have hl : HasFieldLimit (atTop : Filter ℕ) (fun _ => μ) μ :=
    ⟨tendsto_const_nhds, fun n s => ⟨h n s, fun _ => h n s, tendsto_const_nhds⟩⟩
  exact (pass_word hl f g).1

theorem integrable_word_ofFn (h : HasProducts μ) {m n : ℕ} (f : Fin m → RealTest)
    (g : Fin n → RealTest) :
    Integrable (fun ω : Field 2 =>
      (∏ i, magnetic ω (f i)) * starRingEnd ℂ (∏ j, magnetic ω (g j))) μ.toMeasure := by
  simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
    integrable_word h (List.ofFn f) (List.ofFn g)

/-- The same filter controls both angular components and every order. -/
theorem tendsto_moment (hl : HasFieldLimit L X μ) (f g : List RealTest) :
    Tendsto (fun i => moment (X i) f g) L (𝓝 (moment μ f g)) :=
  (pass_word hl f g).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
