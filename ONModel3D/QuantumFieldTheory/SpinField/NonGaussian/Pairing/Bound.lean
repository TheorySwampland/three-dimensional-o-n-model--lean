module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Color
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment

/-! The two inputs to elimination of the mixed deficits, both stated for
one Euclidean field law. They pass simultaneously to a joint moment limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical Filter MeasureTheory Finset
open scoped Topology

variable {μ : FieldLaw 2} {n : ℕ}

/-- Wick sum using the actual pair moments of the vector readings. -/
def wickMoment (μ : FieldLaw 2) (g : Fin n → SpinTest 2) : ℝ :=
  pairSum (fun i j => ∫ ω, ω (g i) * ω (g j) ∂μ.toMeasure) univ

/-- Pair moment on the reference component. -/
def axisKernel (μ : FieldLaw 2) (f : Fin n → RealTest) (i j : Fin n) : ℝ :=
  ∫ ω, ω (componentTest 0 (f i)) * ω (componentTest 0 (f j)) ∂μ.toMeasure

/-- Projection invariance and the same-color comparison on nonnegative tests.
The tests in different positions need not be distinct. -/
structure WordBound (μ : FieldLaw 2) : Prop where
  projection : ∀ {k : ℕ} {e : SpinSpace 2}, ‖e‖ = 1 → ∀ f : Fin k → RealTest,
    mixedMoment μ (fun i => directionalTest e (f i)) =
      mixedMoment μ (fun i => componentTest 0 (f i))
  comparison : ∀ {k : ℕ} (l : Fin k → Fin 2) {f : Fin k → RealTest},
    (∀ i x, 0 ≤ f i x) →
      0 ≤ mixedMoment μ (fun i => componentTest (l i) (f i)) ∧
      mixedMoment μ (fun i => componentTest (l i) (f i)) ≤
        pairSum (sameColor l (axisKernel μ f)) univ

theorem WordBound.pair (h : WordBound μ) (a b : Fin 2) {u v : RealTest}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (∫ ω, ω (componentTest a u) * ω (componentTest b v) ∂μ.toMeasure) =
      if a = b then (∫ ω, ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure)
      else 0 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    have he : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single,PiLp.norm_single]
    simpa only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using!
      h.projection he ![u,v]
  · have hf : ∀ i x, 0 ≤ ![u,v] i x := by
      intro i
      fin_cases i
      · exact hu
      · exact hv
    obtain ⟨hp,hl⟩ := h.comparison ![a,b] hf
    rw [show (univ : Finset (Fin 2)) = {0,1} by decide,
      pairSum_pair _ (by decide : (0 : Fin 2) < 1)] at hl
    simp only [sameColor,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,hab,ite_false] at hp hl ⊢
    exact le_antisymm hl hp

/-- The comparison uses precisely the two-point functions of the word. -/
theorem WordBound.wick (h : WordBound μ) (l : Fin n → Fin 2) {f : Fin n → RealTest}
    (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ mixedMoment μ (fun i => componentTest (l i) (f i)) ∧
    mixedMoment μ (fun i => componentTest (l i) (f i)) ≤
      wickMoment μ (fun i => componentTest (l i) (f i)) := by
  obtain ⟨hp,hl⟩ := h.comparison l hf
  exact ⟨hp,hl.trans_eq (pairSum_congr _ fun i _ j _ => (h.pair _ _ (hf i) (hf j)).symm)⟩

theorem tendsto_sameColor {ι α : Type} [LinearOrder ι] {L : Filter α} (l : ι → Fin 2)
    {C : α → ι → ι → ℝ} {D : ι → ι → ℝ}
    (hc : ∀ i j, Tendsto (fun a => C a i j) L (𝓝 (D i j))) (s : Finset ι) :
    Tendsto (fun a => pairSum (sameColor l (C a)) s) L (𝓝 (pairSum (sameColor l D) s)) := by
  apply tendsto_pairSum
  intro i j
  by_cases hij : l i = l j
  · simpa only [sameColor,hij,ite_true] using hc i j
  · simp only [sameColor,hij,ite_false]
    exact tendsto_const_nhds

theorem WordBound.of_tendsto {α : Type} {L : Filter α} [L.NeBot] {ρ : α → FieldLaw 2}
    (hl : HasFieldLimit L ρ μ) (h : ∀ᶠ a in L, WordBound (ρ a)) : WordBound μ where
  projection he f := tendsto_nhds_unique
    ((hl.2 _ _).2.2.congr' (h.mono fun _ ha => ha.projection he f)) (hl.2 _ _).2.2
  comparison l f hf := by
    have hm := (hl.2 _ (fun i => componentTest (l i) (f i))).2.2
    refine ⟨ge_of_tendsto hm (h.mono fun _ ha => (ha.comparison l hf).1),
      le_of_tendsto_of_tendsto hm
        (tendsto_sameColor l (C := fun a => axisKernel (ρ a) f) (D := axisKernel μ f)
          (fun i j => Ratio.tendsto_pair hl _ _) univ)
        (h.mono fun _ ha => (ha.comparison l hf).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
