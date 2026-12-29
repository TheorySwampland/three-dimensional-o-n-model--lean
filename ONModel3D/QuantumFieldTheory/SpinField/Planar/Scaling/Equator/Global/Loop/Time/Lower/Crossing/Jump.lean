module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Take the weak boundary difference on the ambient ultraproduct, before translating the endpoints back. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Filter Light.Ultra
open Complex (I)
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (D : Flow E) (V : Ultrafilter ι) (X Y : operators E) (s u : ℝ)

def triple (z w r : ℂ) : Space V E →L[ℂ] Space V E :=
  D.evolution V z * (operator V X * (D.evolution V w * (operator V Y * D.evolution V r)))

def jump (a : ℝ) : Space V E →L[ℂ] Space V E :=
  let z : ℂ := a + u*I
  let w : ℂ := a + -(u*I)
  triple D V X Y (((s:ℂ)-z)*I) (z*I) (s*I) -
    triple D V Y X (s*I) (w*I) (((s:ℂ)-w)*I)

private theorem uniform_heat (z : ℂ) : ‖D.evolution V z‖ ≤ 1 := by
  apply norm_operator V zero_le_one
  refine .of_forall fun i => ?_
  rw [Flow.time]
  change ‖if 0 ≤ z.im then D.T i z else 0‖ ≤ 1
  split
  · exact D.bound i z ‹_›
  simp

theorem triple_bound (z w r : ℂ) : ‖triple D V X Y z w r‖ ≤ ‖operator V X‖ * ‖operator V Y‖ := by
  have h₀ := uniform_heat D V
  have hl (z : ℂ) (T : Space V E →L[ℂ] Space V E) :
      ‖D.evolution V z * T‖ ≤ ‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (h₀ _))
  refine (hl z _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  exact (hl w _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h₀ _)))

theorem jump_bound (a : ℝ) :
    ‖jump D V X Y s u a‖ ≤ ‖operator V X‖*‖operator V Y‖ + ‖operator V Y‖*‖operator V X‖ :=
  by
    unfold jump
    dsimp only
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add (triple_bound D V X Y _ _ _) (triple_bound D V Y X _ _ _)

def boundaryDifference : Space V E →L[ℂ] Space V E :=
  Light.Edge.weak (Ultrafilter.of (𝓝[>] (0:ℝ))) (jump D V X Y s u) (jump_bound D V X Y s u)

theorem boundary_inner (x y : Space V E) {c : ℂ}
    (h : Tendsto (fun a => inner ℂ x (jump D V X Y s u a y)) (𝓝[>] 0) (𝓝 c)) :
    inner ℂ x (boundaryDifference D V X Y s u y) = c :=
  tendsto_nhds_unique
    (Light.Edge.weak_inner (Ultrafilter.of (𝓝[>] (0:ℝ))) _ (jump_bound D V X Y s u) x y)
    (h.mono_left (Ultrafilter.of_le _))

variable {D V X Y s u}

theorem Passage.zero {x y : sections E}
    (h : Passage V s u (rawPlus D X Y x y s) (rawMinus D X Y x y s)) :
    inner ℂ (vector V x) (boundaryDifference D V X Y s u (vector V y)) = 0 := by
  apply boundary_inner
  apply h.weak
  intro a ha has
  let z : ℂ := a + u*I
  let w : ℂ := a + -(u*I)
  have hz : z.re = a := by simp [z]
  have hw : w.re = a := by simp [w]
  have hp := rawPlus_tendsto D V X Y x y (s := s) (z := z) (by rw [hz]; exact ha.le)
    (by rw [hz]; exact has.le)
  have hm := rawMinus_tendsto D V X Y x y (s := s) (z := w) (by rw [hw]; exact ha.le)
    (by rw [hw]; exact has.le)
  simp only [jump,triple,sub_apply,inner_sub_right,mul_apply_eq_comp]
  exact hp.sub hm

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
