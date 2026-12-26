module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Point

/-! Auxiliary translations with gap three times the scale remove all the rows crossing
the requested cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset
open Module
open Cumulant.Count (Index position value_pair pair point)
open Table.Position (energy rankAt linear value)

variable {ι : Type} [Fintype ι] {x : ι → Site} {A : Finset ι} {t L : ℝ}

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Cumulant.Model (IsFace)
open Table.Rank (integer direction)
open Cumulant.Count (fullPrice)

/-- Every direction is a height up to the factor two on the coordinate normals. -/
theorem face_upper (a : Fin 9) : ∃ n : Normal, IsFace n ∧ ∀ y z : Site,
    |((n.ht y - n.ht z : ℤ) : ℝ)| ≤ 2 * |pair a ((fun c => (y c : ℝ)) - fun c => (z c : ℝ))| := by
  have ax (c : Fin 3) (y z : Site)
      (he : pair a ((fun c => (y c : ℝ)) - fun c => (z c : ℝ)) = y c - (z c : ℝ)) :
      |(((Normal.axis c).ht y - (Normal.axis c).ht z : ℤ) : ℝ)| ≤
        2 * |pair a ((fun c => (y c : ℝ)) - fun c => (z c : ℝ))| := by
    change |((2 * y c - 2 * z c : ℤ) : ℝ)| ≤ _
    rw [he, ← mul_sub, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, abs_mul, abs_two]
  have dg (k i : Fin 3) (h : k ≠ i) (s : ℤ) (hs : s = 1 ∨ s = -1) (y z : Site)
      (he : pair a ((fun c => (y c : ℝ)) - fun c => (z c : ℝ)) =
        ((y k + s * y i - (z k + s * z i) : ℤ) : ℝ)) :
      |(((Normal.diag k i h s hs).ht y - (Normal.diag k i h s hs).ht z : ℤ) : ℝ)| ≤
        2 * |pair a ((fun c => (y c : ℝ)) - fun c => (z c : ℝ))| := by
    rw [he]
    exact le_mul_of_one_le_left (abs_nonneg _) one_le_two
  fin_cases a
  · exact ⟨.axis 0,.inl ⟨0,rfl⟩,fun y z => ax 0 y z (by simp [pair, Fin.sum_univ_three, direction, integer])⟩
  · exact ⟨.axis 1,.inl ⟨1,rfl⟩,fun y z => ax 1 y z (by simp [pair, Fin.sum_univ_three, direction, integer])⟩
  · exact ⟨.axis 2,.inl ⟨2,rfl⟩,fun y z => ax 2 y z (by simp [pair, Fin.sum_univ_three, direction, integer])⟩
  · exact ⟨.diag 0 1 (by decide) 1 (.inl rfl),.inr ⟨0,1,_,1,_,rfl⟩,fun y z =>
      dg 0 1 _ 1 _ y z (by simp [pair, Fin.sum_univ_three, direction, integer]; ring)⟩
  · exact ⟨.diag 0 1 (by decide) (-1) (.inr rfl),.inr ⟨0,1,_,(-1),_,rfl⟩,fun y z =>
      dg 0 1 _ (-1) _ y z (by simp [pair, Fin.sum_univ_three, direction, integer]; ring)⟩
  · exact ⟨.diag 0 2 (by decide) 1 (.inl rfl),.inr ⟨0,2,_,1,_,rfl⟩,fun y z =>
      dg 0 2 _ 1 _ y z (by simp [pair, Fin.sum_univ_three, direction, integer]; ring)⟩
  · exact ⟨.diag 0 2 (by decide) (-1) (.inr rfl),.inr ⟨0,2,_,(-1),_,rfl⟩,fun y z =>
      dg 0 2 _ (-1) _ y z (by simp [pair, Fin.sum_univ_three, direction, integer]; ring)⟩
  · exact ⟨.diag 1 2 (by decide) 1 (.inl rfl),.inr ⟨1,2,_,1,_,rfl⟩,fun y z =>
      dg 1 2 _ 1 _ y z (by simp [pair, Fin.sum_univ_three, direction, integer]; ring)⟩
  · exact ⟨.diag 1 2 (by decide) (-1) (.inr rfl),.inr ⟨1,2,_,(-1),_,rfl⟩,fun y z =>
      dg 1 2 _ (-1) _ y z (by simp [pair, Fin.sum_univ_three, direction, integer]; ring)⟩

omit [Fintype ι] in
theorem closed_of_offset {y : ι → Site} {U : ι → List (Finset ι)}
    (h : Merge.Offset (3*L) x y U) (hL : 0 < L)
    (ha : ∀ i j, Merge.shares U i j → (i ∈ A ↔ j ∈ A)) : Closed y L A := by
  intro i j a h₁
  apply ha
  by_contra hs
  obtain ⟨n,hn,h₂⟩ := face_upper a
  have h₃ := (h.far i j hs n hn).trans (h₂ _ _)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
