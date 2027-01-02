module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Correspondence
import Mathlib.Tactic.Linarith

/-! Reserve the preceding scale for every old word. Only the
cardinality and the lower bound on its physical units depend on
the observation depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Network
open Network.Flow (Frame)
open Contact (Words)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B C W : ℝ} {D j j' : ℕ} {i : ℤ}

theorem previous (F : Frame κ) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j, Meet.Weight.start C (F.size t) ≤ j-1 →
      ∀ {ε u}, Ready ε t j u → u.card ≤ j-1 → Ready ε t (j-1) u := by
  obtain ⟨C,hC,h⟩ := Magnetic.Word.Geometry.third F
  refine ⟨C,hC,fun t j hj ε u hu hn => ⟨hu.safe,hn,?_,hu.positions⟩⟩
  exact fun q hq => ⟨h t _ hj q (hu.safe.allowed _ hq),(hu.units _ hq).2⟩

theorem depth_room (hB : 0 ≤ B) (hC : 1 ≤ C) (hW : 1 ≤ W)
    (hD : C*(1+B)+B+1 ≤ D) (hj : (D:ℝ)*W ≤ j)
    (hi : (j':ℤ) = j+i) (hu : |(i:ℝ)| ≤ B*W)
    {t : F.Tone} (ht : F.size t ≤ B*W) :
    Meet.Weight.start C (F.size t) ≤ j'-1 ∧ B*W ≤ ((j'-1:ℕ):ℝ) := by
  have hw : 0 ≤ W := zero_le_one.trans hW
  have hi' : (j':ℝ) = j+(i:ℝ) := by exact_mod_cast hi
  have h₁ : C*(1+B)*W+1 ≤ j' := by
    linarith only [mul_le_mul_of_nonneg_right hD hw,hj,hi',(abs_le.mp hu).1,hW]
  have h₂ : (j':ℝ) ≤ ((j'-1:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : j' ≤ j'-1+1)
  have h₃ : C*(1+B)*W ≤ ((j'-1:ℕ):ℝ) := by linarith only [h₁,h₂]
  constructor
  · apply Nat.ceil_le.mpr
    rw [mul_assoc] at h₃
    exact (mul_le_mul_of_nonneg_left (by linarith only [hW,ht] :
      1+F.size t ≤ (1+B)*W) (zero_le_one.trans hC)).trans h₃
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hw) h₃
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one hB) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
