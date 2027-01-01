module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region
public import Mathlib.Algebra.Group.ForwardDiff

/-! Refine a translated reading without changing the physical coefficient or the chosen direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move mem_move)
open Word.Survey (Sheet innerSheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Reference.Expansion ℕ A X} {s k m n j N : ℕ} {e : Site} {x : X}
    {S V : Finset Site}

def Compatible (U : Reference.Expansion ℕ A X) :=
  ∀ (s k : ℕ) (x : X) (v z : Site) {S V : Finset Site} (h : StatisticalMechanics.move z S ⊆ V)
    (f : (↥S → A) → ℝ), read U s k x v (f ∘ crop h) = read U s k x (v+z) f

theorem compatible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Meet.Reading.Tests A E)
    (b : Meet.Posterior.Base ℕ X (E →L[ℝ] ℝ))
    (r : ℕ → FormalMultilinearSeries ℝ X (Meet.Resolvent.Sequence (X × (E →L[ℝ] ℝ))))
    (i : ℤ) : Compatible (B.cylinders.words b r i) := by
  intro s k x v z S V h f
  have h₁ : StatisticalMechanics.move (v+z) S ⊆ StatisticalMechanics.move v V := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hj
    change (v+z)+u ∈ StatisticalMechanics.move v V
    rw [add_assoc,mem_move]
    exact h ((mem_move _ _).mpr hu)
  rw [read,read,Ancestor.marginal B b r i s k _ h₁]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [Function.comp_apply]
  refine congrArg (fun g => f g * _) ?_
  funext t
  exact congrArg y (Subtype.ext (add_assoc v z t.val).symm)

theorem Compatible.sub (hU : Compatible U) (v z : Site) (h : StatisticalMechanics.move z S ⊆ V)
    (f : (↥S → A) → ℝ) :
    w U s k x v (f ∘ crop h) = read U s k x (v+z) f - read U s k x z f := by
  rw [w,hU s k x v z h f,hU s k x 0 z h f,zero_add]

theorem axis_mem (he : ‖e‖ ≤ 1) (j : ℕ) : j • e ∈ box j := by
  rw [Critical.mem_box_norm]
  exact norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq
    (mul_one _))

def sample (N : ℕ) (e : Site) (f : (↥(box n) → A) → ℝ) (j : ℕ)
    (y : ↥(box (2*N)) → A) :=
  if h : StatisticalMechanics.move (j • e) (box n) ⊆ box (2*N) then f (crop h y) else 0

omit [Fintype A] in
theorem sample_le {f : (↥(box n) → A) → ℝ} (hf : ∀ y, |f y| ≤ 1)
    (y : ↥(box (2*N)) → A) : |sample N e f j y| ≤ 1 := by
  unfold sample
  split
  · exact hf _
  simp

theorem Compatible.sample_eq (hU : Compatible U) (he : ‖e‖ ≤ 1)
    (f : (↥(box n) → A) → ℝ) (hj : j+n ≤ 2*N) :
    w U s k x e (sample N e f j ∘ innerSheet N) =
      fwdDiff 1 (fun i : ℕ => read U s k x (i • e) f) j := by
  have h : StatisticalMechanics.move (j • e) (box n) ⊆ box (2*N) := move_inside (axis_mem he j) hj
  have h' : StatisticalMechanics.move (j • e) (box n) ⊆ box (4*N) := h.trans (Critical.Cut.box_subset (by omega))
  have heq : sample N e f j ∘ innerSheet N = f ∘ crop h' := by
    funext y
    rw [Function.comp_apply,sample,dite_eq_left h]
    rfl
  rw [heq,hU.sub,fwdDiff,add_smul,one_smul,add_comm e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
