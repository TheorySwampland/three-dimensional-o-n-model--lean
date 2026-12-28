module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Transfer

/-! # Exact composition of the finite-volume wall kernels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I]
  {W U V F G : (I → Circle) → ℝ} {A B R S T : Finset I} {C : ℝ}

open Determinant

/-- The uncut law is used at every conditional expectation. Only the
coordinates of the integral operators use the two auxiliary densities. -/
theorem pair_eq (hw : Good W) (n : ℕ) (X : ℕ → Finset I) (U V : ℕ → (I → Circle) → ℝ)
    (hu : ∀ i, Good (U i)) (hv : ∀ i, Good (V i))
    (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ i < n, Disjoint (X i) (X (i+1)))
    (h₀ : ∃ A B, Screens W (X 0) A B ∧ DependsOn F (A : Set I) ∧ DependsOn G (B : Set I))
    (hs : ∀ i < n, ∃ A B, Screens W (X (i+1)) A B ∧ X i ⊆ A ∧ DependsOn G (B : Set I)) :
    pair (XY.product I) (fun i => mass W (X i) (U i) (V i))
      (fun i => link W (X i) (X (i+1)) (U i) (V (i+1)))
      (endpoint W (X 0) (V 0) F) (endpoint W (X n) (U n) G) n =
        Twist.average W (fun z => F z * G z) := by
  let p i := mass W (X i) (U i) (V i)
  let K i := link W (X i) (X (i+1)) (U i) (V (i+1))
  let f := endpoint W (X 0) (V 0) F
  have H (i : ℕ) (hi : i ≤ n) :
      ∃ P : (I → Circle) → ℝ, Continuous P ∧ DependsOn P (X i : Set I) ∧
        Twist.average W (fun z => F z * G z) = Twist.average W (fun z => P z * G z) ∧
        evolve (XY.product I) p K f i =
          fun x => P x * marginal (X i) W x / V i x := by

    induction i with
    | zero =>
      obtain ⟨A,B,h,hF,hG⟩ := h₀
      exact ⟨conditional (X 0) W F,hw.conditional _ hf,conditional_local _ _ _,
        h.relay hw hf hg hF hG,rfl⟩
    | succ i ih =>
      obtain ⟨P,hp,hP,havg,he⟩ := ih (by omega)
      obtain ⟨A,B,h,hA,hG⟩ := hs i hi
      refine ⟨conditional (X (i+1)) W P,hw.conditional _ hp,conditional_local _ _ _,
        havg.trans (h.relay hw hp hg (hP.mono (Finset.coe_subset.mpr hA)) hG),?_⟩
      rw [evolve,he]
      funext y
      exact link_integral hw (hu i) (hv i) (hd i hi) hp hP y
  obtain ⟨P,hp,hP,havg,he⟩ := H n le_rfl
  change pair (XY.product I) p K f _ n = _
  rw [pair,he,havg]
  exact terminal_integral hw (hu n) (hv n) hp hg hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
