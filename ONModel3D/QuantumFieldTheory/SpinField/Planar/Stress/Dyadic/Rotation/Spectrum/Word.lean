module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step

/-! # Untruncated time-ordered lattice magnetic moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

namespace Layer

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable (L : Layer ν t H)

private theorem build (a : Letter) (xs : List Letter)
    (hs : (a :: xs).Pairwise fun b c => b.2 t < c.2 t) :
    ∃ w : HalfWord t, L.word (a :: xs) L.vac = L.V w ∧
      ∀ σ, w.read σ = evaluate (a :: xs) (moveSpin (-a.2) σ) := by
  induction xs generalizing a with
  | nil =>
    refine ⟨(HalfWord.empty t).insert a.1, ?_, ?_⟩
    · rw [word, vac, L.insert]
    · intro σ
      rw [HalfWord.read_insert, HalfWord.read_empty, evaluate_cons, evaluate_nil]
      simp [moveSpin]
  | cons b zs ih =>
    obtain ⟨hab, hz⟩ := List.pairwise_cons.mp hs
    obtain ⟨w, hw, hv⟩ := ih b hz
    let d := b.2 - a.2
    have hd : 0 ≤ d t := sub_nonneg.mpr (hab b List.mem_cons_self).le
    refine ⟨(w.shift d hd).insert a.1, ?_, ?_⟩
    · rw [word, mul_apply_eq_comp, mul_apply_eq_comp, hw, L.step_apply d hd, L.insert]
    · intro σ
      have he : moveSpin (-b.2) (moveSpin d σ) = moveSpin (-a.2) σ := by
        funext v
        change σ (d + (-b.2 + v)) = σ (-a.2 + v)
        congr 1
        unfold d
        abel
      rw [HalfWord.read_insert, HalfWord.read_shift, hv, he,
        evaluate_cons a, show moveSpin (-a.2) σ a.2 = σ 0 by simp [moveSpin]]

theorem word_moment (hν : IsFreeBoundaryState betaChi ν)
    (xs : List Letter) (hs : xs.Pairwise fun a b => a.2 t < b.2 t) :
    ⟪L.vac, L.word xs L.vac⟫_ℂ = (∫ σ, evaluate xs σ ∂ν.toMeasure : ℝ) := by
  cases xs with
  | nil =>
    rw [word, one_apply_eq_self, vac, L.pair, kernel]
    simp
  | cons a ys =>
    obtain ⟨w, he, hv⟩ := L.build a ys hs
    have hm := (Threshold.reflected hν).1.stationary (-a.2)
    have hg := integral_map hm.aemeasurable (evaluate_continuous (a :: ys)).aestronglyMeasurable
    rw [hm.map_eq] at hg
    rw [he, vac, L.pair, kernel, hg]
    simp only [HalfWord.read_empty, one_mul, hv]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
