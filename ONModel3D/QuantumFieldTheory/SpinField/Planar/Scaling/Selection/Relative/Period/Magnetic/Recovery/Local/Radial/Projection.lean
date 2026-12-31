module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Inside


/-! Extend the two endpoint identities to spans of observations.
No passage of a derivative through a limit occurs in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


variable {x d : ℕ → E} {v : ι → ℕ → E} {S : Set (E →L[ℝ] ℝ)}

theorem extend_inner (hs : S.Nonempty)
    (h : ∀ L ∈ S, solves A u (fun i n => L (v i n)) (fun n => L (d n)) (fun n => L (x n))) :
    ∀ L ∈ Submodule.span ℝ S,
      solves A u (fun i n => L (v i n)) (fun n => L (d n)) (fun n => L (x n)) := by
  intro L hL
  induction hL using Submodule.span_induction with
  | mem _ hL => exact h _ hL
  | zero =>
    obtain ⟨L,hL⟩ := hs
    simpa only [zero_smul,_root_.zero_apply] using! (h L hL).right_smul 0
  | add L M _ _ hL hM => exact hL.right_add hM
  | smul c L _ hL => exact hL.right_smul c

theorem extend_outer (hs : S.Nonempty)
    (h : ∀ L ∈ S, solves A (fun i n => L (v i n)) u (fun n => L (d n)) (fun n => L (x n))) :
    ∀ L ∈ Submodule.span ℝ S,
      solves A (fun i n => L (v i n)) u (fun n => L (d n)) (fun n => L (x n)) := by
  intro L hL
  induction hL using Submodule.span_induction with
  | mem _ hL => exact h _ hL
  | zero =>
    obtain ⟨L,hL⟩ := hs
    simpa only [zero_smul,_root_.zero_apply] using! (h L hL).left_smul 0
  | add L M _ _ hL hM => exact hL.left_add hM
  | smul c L _ hL => exact hL.left_smul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
