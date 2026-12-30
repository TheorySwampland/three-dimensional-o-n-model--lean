module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Recover the formal series from finitely many scalar directions in
each degree. Uniform estimates on directions give operator estimates,
and Borel restrictions pass to every multilinear evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Module Meet.Weight WordJet PowerSeries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ} [FiniteDimensional ℝ X]
    {p q : X → Direction} {M : ℝ}

/-- Each graded term is the diagonal of a multilinear map. -/
def Graded (p : X → Direction) : Prop :=
  ∀ k, ∃ f : Coeff X ℝ k, ∀ x, f (fun _ => x) = coeff k (p x)

def sample (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (k : ℕ) := Classical.choice (sampling X k)

def represent (p : X → Direction) : FormalMultilinearSeries ℝ X ℝ :=
  fun k => (sample X k).restore (fun i => coeff k (p ((sample X k).point i)))

theorem Graded.diagonal (h : Graded p) (k : ℕ) (x : X) :
    represent p k (fun _ => x) = coeff k (p x) := by
  obtain ⟨f,hf⟩ := h k
  simp only [represent,← hf,Sampling.diagonal]

theorem represent_sub (p q : X → Direction) (k : ℕ) :
    represent (p-q) k = represent p k - represent q k := by
  unfold represent
  rw [← map_sub]
  congr 1

theorem represent_bound (hM : 0 ≤ M) (h : ∀ x : X, ‖x‖ ≤ 1 → |coeff k (p x)| ≤ M) :
    ‖represent p k‖ ≤ ‖(sample X k).restore‖ * M := by
  refine ((sample X k).restore.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hM).mpr fun i => ?_) (norm_nonneg _))
  exact h _ ((sample X k).small i)

theorem represent_measurable {Ω : Type*} [MeasurableSpace Ω] {p : Ω → X → Direction}
    {s : Set Ω} (h : ∀ x : X, ‖x‖ ≤ 1 →
      Measurable (s.indicator fun t => coeff k (p t x))) (y : Fin k → X) :
    Measurable (s.indicator fun t => represent (p t) k y) := by
  let a := sample X k
  let f (t : Ω) (i : Fin a.n) := coeff k (p t (a.point i))
  let L : (Fin a.n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => a.restore z y
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  have hm : Measurable (s.indicator f) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have he : (fun t => s.indicator f t i) = s.indicator (fun t => f t i) := by
      funext t
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht]
      rfl
    rw [he]
    exact h _ (a.small i)
  have he : s.indicator (fun t => represent (p t) k y) = L ∘ s.indicator f := by
    funext t
    rw [Function.comp_apply]
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      rfl
    rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,map_zero]
  rw [he]
  exact L.continuous_of_finiteDimensional.measurable.comp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
