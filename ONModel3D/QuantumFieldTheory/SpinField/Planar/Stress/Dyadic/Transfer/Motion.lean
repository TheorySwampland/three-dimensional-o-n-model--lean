module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Long

/-! The integrated affine error splits into an error of rigid motion
and the two omitted long tuple sums. Separate estimates for these
terms can use different decompositions of the observed report space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I}
    {M L E F G H : ℝ} {c : Part}

local notation "Sample" => SpinConfiguration 2 × (I × Fin 2 → ℝ)
local notation "μ" => ν.toMeasure.prod (Grid.noise I)

/-- Error of the rigid-motion formula before applying the diameter cutoff. -/
def MotionBound (T : Grid.Table I) (ν : Grid.Law) (c : Part) (E : ℝ) : Prop :=
  ∃ g : SpinConfiguration 2 × (I × Fin 2 → ℝ) → ℝ,
    Integrable g (ν.toMeasure.prod (Grid.noise I)) ∧
    (∀ᵐ p ∂ν.toMeasure.prod (Grid.noise I),
      let D := Table.ofPosterior T.pos ν T.signal T.velocity (Grid.report T p.1 p.2)
      |D.pairError (affineJet (polarization c)) +
        D.tripleError (affineJet (polarization c)) (affineFlux (polarization c) 0)| ≤ g p) ∧
    (∫ p, g p ∂ν.toMeasure.prod (Grid.noise I)) ≤ E

theorem MotionBound.of_ordered {e f : Sample → ℝ}
    (he : Integrable e μ) (hf : Integrable f μ)
    (hE : (∫ p, e p ∂μ) ≤ E) (hF : (∫ p, f p ∂μ) ≤ F)
    (hb : ∀ᵐ p ∂μ,
      let D := Table.ofPosterior T.pos ν T.signal T.velocity (Grid.report T p.1 p.2)
      ∃ U : Ordered D, U.VertexError (affineJet (polarization c)) (e p) ∧
        U.EdgeError (affineJet (polarization c)) (affineFlux (polarization c) 0) (f p) ∧
        0 ≤ f p) :
    MotionBound T ν c (36 * Fintype.card I * E + 108 * (Fintype.card I : ℝ) ^ 2 * F) := by
  let a : ℝ := 36 * Fintype.card I
  let b : ℝ := 108 * (Fintype.card I : ℝ) ^ 2
  refine ⟨fun p => a * e p + b * f p, (he.const_mul a).add (hf.const_mul b), ?_, ?_⟩
  · filter_upwards [hb] with p hp
    obtain ⟨U, hv, ht, hf'⟩ := hp
    exact (abs_add_le _ _).trans (add_le_add hv.bound (ht.bound hf'
      ((affine_closed (polarization_trace c)).potential 0).2))
  rw [integral_add (he.const_mul a) (hf.const_mul b), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hE (by unfold a; positivity))
    (mul_le_mul_of_nonneg_left hF (by unfold b; positivity))

theorem Residual.of_motion (h : MotionBound T ν c E)
    (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L)
    (h₂ : LongBound T ν M 2 G) (h₃ : LongBound T ν M 3 H)
    (hG : 0 ≤ G) (hH : 0 ≤ H) :
    Residual T ν M c
      (E + 4096 * L ^ 3 * (tupleCount I 2 * G + tupleCount I 3 * H)) := by
  obtain ⟨g, hg, hb, hE⟩ := h
  obtain ⟨hi, hi'⟩ := h₂.integral hG
  obtain ⟨hj, hj'⟩ := h₃.integral hH
  let f := fun (n : ℕ) (p : Sample) => longCost T ν (Grid.report T p.1 p.2) M n
  let a := 4096 * L ^ 3
  have ha : 0 ≤ a := by
    have := zero_le_one.trans hL
    unfold a
    positivity
  refine ⟨fun p => g p + a * (f 2 p + f 3 p), hg.add ((hi.add hj).const_mul a), ?_, ?_⟩
  · filter_upwards [hb] with p hp
    exact (abs_sub _ _).trans (add_le_add hp
      (affine_defect_bound T ν (Grid.report T p.1 p.2) M c hL hpos))
  have hs : Integrable (fun p => f 2 p + f 3 p) μ := hi.add hj
  change Integrable (f 2) μ at hi
  change Integrable (f 3) μ at hj
  dsimp only
  rw [integral_add hg (hs.const_mul a), integral_const_mul, integral_add hi hj]
  exact add_le_add hE (mul_le_mul_of_nonneg_left (add_le_add hi' hj') ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
