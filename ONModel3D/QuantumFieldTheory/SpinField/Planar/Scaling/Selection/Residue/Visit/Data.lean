module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Defect

/-! The strong table V is used in the stationary comparison. The
controlled derivative takes values in U. The same two restrictions
are used for the actual polynomial and for the reference trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Selection.Path Set

structure ReferenceData (X E V U : Type*) (T : ℝ → Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)] where
  Z : X → V
  f : X → X
  W : V → E →L[ℝ] U
  D : V → E →L[ℝ] E
  L : V →L[ℝ] U
  P : U →L[ℝ] E
  R : ∀ η, U →L[ℝ] T η
  contract : ‖L‖ ≤ 1
  rows : Restricts P R

namespace ReferenceData

variable {X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    (S : ReferenceData X E V U T)

def detector : V →L[ℝ] E := S.P.comp S.L

def jacobian : X →L[ℝ] E := S.detector.comp (fderiv ℝ S.Z 0)

def frame {ι : Type} (π : (ι → ℝ) → X) : Frame ι X E T :=
  reserve S.P S.jacobian S.R ((S.L ∘ S.Z) ∘ π) (S.f ∘ π) ((S.W ∘ S.Z) ∘ π) ((S.D ∘ S.Z) ∘ π)

def polynomial (k : ℕ) (Y : FormalMultilinearSeries ℝ E V)
    (g : FormalMultilinearSeries ℝ E E) : Moving E T where
  Y η := (S.R η).comp S.L ∘ Y.partialSum (k+1)
  g := g.partialSum (k+1)
  W η v := (S.R η).comp (S.W (Y.partialSum (k+1) v))
  D v := S.D (Y.partialSum (k+1) v)

variable {ι : Type} [DecidableEq ι]
    (π : (ι → ℝ) → X) (k : ℕ) (Y : FormalMultilinearSeries ℝ E V)
    (g : FormalMultilinearSeries ℝ E E) (y : ι → ℝ) (i : ι)

def flow : Flow E T :=
  (S.frame π).flow (S.polynomial k Y g) y i

omit [DecidableEq ι] in
theorem frame_column (h₀ : π 0 = 0) (y : ι → ℝ) :
    (S.frame π).φ y = magnetic S.detector S.Z (π y) := by
  simp only [frame, reserve, detector, magnetic, Function.comp_apply, ContinuousLinearMap.comp_apply,
    h₀, map_sub]

theorem evaluation : Evaluation (S.flow π k Y g y i) k Y
    (S.L.compFormalMultilinearSeries Y) g S.W S.D := by
  refine ⟨rfl, fun _ _ => rfl, ?_⟩
  intro η hη
  refine ⟨S.R η, (S.rows η hη).1, ?_, fun _ _ => rfl⟩
  funext v
  change S.R η (S.L (Y.partialSum (k+1) v)) =
    S.R η ((S.L.compFormalMultilinearSeries Y).partialSum (k+1) v)
  simp only [FormalMultilinearSeries.partialSum, map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem onPath (h₀ : π 0 = 0)
    (he : magnetic S.detector S.Z (π y) = S.detector (origin Y - S.Z 0)) :
    Meet.OnPath (S.flow π k Y g y i) k Y g (S.Z (π (axis y i 0)))
      (S.detector (S.Z (π (axis y i 0)) - origin Y)) := by
  refine ⟨?_, rfl, ?_⟩
  · change (S.frame π).φ (axis y i 0) - (S.frame π).φ y = _
    rw [S.frame_column π h₀, S.frame_column π h₀, he, magnetic, ← map_sub,
      sub_sub_sub_cancel_right]
  intro η hη
  exact ⟨(S.R η).comp S.L, ((S.R η).opNorm_comp_le S.L).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (S.rows η hη).1).trans S.contract), rfl, rfl⟩

omit [DecidableEq ι] in
theorem polynomial_zero : (S.polynomial k Y g).g 0 = origin g := by
  change g.partialSum (k+1) 0 = _
  rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ']
  have hz (j : ℕ) : g (j+1) (fun _ => 0) = 0 := (g (j+1)).map_zero
  simp only [origin, hz, Finset.sum_const_zero, zero_add]

end ReferenceData
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
