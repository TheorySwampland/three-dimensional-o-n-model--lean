module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Leibniz

/-! Restrict the correction through the fixed loss of table weight.
After differentiation its principal multiplier cancels the extra
term in the uncorrected response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : Family ι X X} {A : Family ι X (X →L[ℝ] E)}

open Secant

def read (L : E →L[ℝ] F) (p : Family ι X E) : Family ι X F :=
  fun i => L.compFormalMultilinearSeries (p i)

theorem fixed_action (L : E →L[ℝ] F) (p : Family ι X E) :
    Close l a (Series.apply (fixed X L) p) (read L p) := by
  refine Close.of_diag fun i n v => ?_
  rw [Series.apply, Series.diag, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n)),
    Nat.sub_zero]
  · rfl
  intro j _ hj
  rw [fixed, constFormalMultilinearSeries_apply_of_ne_zero hj, _root_.zero_apply,
    map_zero, _root_.zero_apply]

theorem factor_read (L : E →L[ℝ] F) (hf : Factor l a (p-q) u A) (hn : ∀ᶠ i in l, 0 ≤ a i) :
    Factor l a (read L p - read L q) u (fixed X L ⋄ A) := by
  have hc : BoundedCoeff l (fixed X L : Family ι X (E →L[ℝ] F)) := bounded_constant _
  have he := ((factor_iff_close hn).mp hf).2
  have hs := he.right (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hc
  have hi : Close l a (read L p - read L q) (Series.apply (fixed X L) (p-q)) :=
    ((fixed_action _ _).symm.sub (fixed_action _ _).symm).trans (right_diff _ _ _ _)
  exact (factor_iff_close hn).mpr ⟨chain_bounded hc hf.bounded,
    hi.trans (hs.trans (chain_apply _ _ _).symm)⟩

theorem corrected_response (L : E →L[ℝ] F) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hu : BoundedCoeff l u) (ha : PositiveScale l a) (hf : Factor l a (p-q) u A)
    {T : Family ι X (X →L[ℝ] F)}
    (ht : Modulo l a u (derivative (read L q) + (fixed X L ⋄ A) ⋄ derivative u) T) :
    Modulo l a u (derivative (read L p)) T := by
  have hi := factor_derivative (factor_read L hf (ha.pos.mono fun _ hi => hi.le)) ha
    (bounded_linear L hp) (bounded_linear L hq) hu
  have hh := (Modulo.refl u (derivative (read L q))).add hi
  rw [add_sub_cancel] at hh
  exact hh.trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
