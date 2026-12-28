module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-!
# Reflection positivity of magnetic pairs

A mirror maps a symmetric pair to a symmetric pair with the reflected
direction, and keeps the order of its two ends. At one common small
width a combination of current words is a combination of spin words in
the same half-space. Its square is nonnegative, and this passes to the
limit of vanishing width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open Stress.Conservation (frame frame_time frame_twice)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

/-- The spin words may have any finite index types. -/
theorem word_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) {J : Type} [Fintype J] (ι : J → Type)
    [∀ j, Fintype (ι j)] (l : ∀ j, ι j → Fin 2) (y : ∀ j, ι j → Point 2)
    (hy : ∀ j, Injective (y j)) (hp : ∀ j k, 0 < y j k 0) (c : J → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      word K (Sum.elim (l i) (l j)) (Sum.elim (fun k => frame.mulVec (y i k)) (y j)) := by
  have hG := Stress.magneticExtension_conformal hν hS h
  have hK := permutes_of_conformal hG
  let e (j : J) := (Fintype.equivFin (ι j)).symm
  let w (j : J) : ScalarStressKernel.PositiveWord 2 (Fin 2) :=
    ⟨Fintype.card (ι j), .inl ∘ l j ∘ e j, y j ∘ e j, (hy j).comp (e j).injective,
      fun k => hp j _⟩
  refine (Stress.Conservation.gram hG.positive w c).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hd : Injective (Sum.elim (fun k => frame.mulVec (y i k)) (y j)) := by
    refine Injective.sumElim ?_ (hy j) fun a b he => ?_
    · exact (show Involutive frame.mulVec from frame_twice).injective.comp (hy i)
    · have ht := congrFun he 0
      rw [frame_time] at ht
      exact (lt_trans (neg_neg_of_pos (hp i a)) (hp j b)).ne ht
  let g : Fin (Fintype.card (ι i) + Fintype.card (ι j)) ≃ ι i ⊕ ι j :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (e i) (e j))
  rw [word_eq hK hd g]
  have hl : Fin.append (ScalarStressKernel.transform frame ∘ (w i).label) (w j).label =
      .inl ∘ (Sum.elim (l i) (l j) ∘ g) := by
    funext k
    cases k using Fin.addCases <;> simp [w, g, ScalarStressKernel.transform]
  have hx : Fin.append (fun k => frame.mulVec ((w i).point k)) (w j).point =
      Sum.elim (fun k => frame.mulVec (y i k)) (y j) ∘ g := by
    funext k
    cases k using Fin.addCases <;> simp [w, g]
  have hs := congrFun (Stress.magneticExtension_spin K _ (Sum.elim (l i) (l j) ∘ g))
    (Sum.elim (fun k => frame.mulVec (y i k)) (y j) ∘ g)
  refine Eq.trans ?_ hs
  exact congrArg₂ (fun p q => Stress.magneticExtension K _ p q) hl hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
