module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! At every depth the actual normalized block rule yields a
translated magnetic marker with the same signed symmetries.
The computation is made conditionally on all input spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open StatisticalMechanics PhaseDiagram Layer.Match Layer.Band
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Layer.Band.Tree (combine child)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {L : ℕ}
    (w : Option I → Site → ℝ) (v : J → Site → ℝ) (m : ℕ) (z b : ℝ)
    (e : Gain) (t : ℝ) (R : Vector I → Law A)

theorem push_marginal (p : Site → Law (A × Bits)) (i : Site) :
    marginal (Tree.push (kernel w v m z b e t R) p i) =
      (Law.array fun d => marginal (p (child m i d))).bind (transmit w v m z b e t) :=
  array_bind _ _ _ (kernel_marginal w v m z b e t R i)

private theorem translate_child (m L : ℕ) (σ : Ω) (i : Site) (d : ↥(box m)) :
    shift (center 0 L (child m i d)) σ =
      shift (center 0 L (child m 0 d)) (shift (center 0 (combine m L) i) σ) := by
  funext x
  rw [Draw.center_child,Draw.center_child]
  simp only [shift,center,smul_zero,zero_add,add_assoc]

theorem Aligned.push {X : Ω → Site → Law (A × Bits)} (h : Aligned L X) :
    Aligned (combine m L) (fun σ => Tree.push (kernel w v m z b e t R) (X σ)) where
  continuous i a := by
    simp_rw [push_marginal,Law.bind_mass,Law.mean,Law.array]
    exact continuous_finsetSum _ fun y _ =>
      (continuous_finsetProd _ fun d _ => h.continuous (child m i d) (y d)).mul continuous_const
  translated σ i := by
    rw [push_marginal,push_marginal]
    have he (d : ↥(box m)) : marginal (X σ (child m i d)) =
        marginal (X (shift (center 0 (combine m L) i) σ) (child m 0 d)) := by
      rw [h.translated,translate_child,h.translated (shift _ σ)]
    simp only [he]
  rotated g U hg σ i := by
    rw [push_marginal,push_marginal]
    exact Color.Carries.bind (fun d => h.rotated g U hg σ (child m i d))
      (transmit_move w v m z g b e t)

theorem Aligned.iterate {P : Sensor (A × Bits) 0 L} (h : Aligned L P.read) (n : ℕ) :
    Aligned (combine (Tree.extent m n) L)
      (Tree.iterate (kernel w v m z b e t R) P n).output.read := by
  have he : (Tree.iterate (kernel w v m z b e t R) P n).output.read =
      fun σ => (Tree.push (kernel w v m z b e t R))^[n+1] (P.read σ) :=
    funext fun σ => Tree.iterate_read _ _ _ _
  rw [he]
  clear he
  induction n with
  | zero => exact h.push w v m z b e t R
  | succ n ih =>
    simp only [Tree.extent,Tree.combine_assoc,Function.iterate_succ_apply' _ (n+1)]
    exact ih.push w v m z b e t R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
