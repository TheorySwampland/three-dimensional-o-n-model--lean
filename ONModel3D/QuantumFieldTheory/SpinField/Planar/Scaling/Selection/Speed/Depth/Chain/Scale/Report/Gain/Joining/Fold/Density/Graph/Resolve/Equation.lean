module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Action

/-! Write each discounted half-line as one linear equation in the drift ideal. The negative direction places the period on the left before solving, so no time-dependent inverse is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024


variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}


local notation "Op" => G →L[ℝ] G
local notation "Col" => Flow.Column X G
local notation "Line" => Flow.Seq (Flow.Column X G)


variable {M : Family ℕ X (G →L[ℝ] G)}
    {P : Family ℕ X (Flow.Seq (Flow.Column X G))}
    {D : ℕ → Family ℕ X (Flow.Column X G)} {R : Family ℕ X (Flow.Column X G)}
local notation "L₀" => Move.read (act X) M
local notation "start₀" => fixed X (Fold.inject (E := Flow.Column X G))
local notation "step₀" => fixed X (push (E := Flow.Column X G) θ)
local notation "S₀" => Series.identity ℕ X (Flow.Seq (Flow.Column X G))

set_option maxRecDepth 5000

theorem positive_equation (h : Price θ k) (hw : PositiveScale l w)
    (hp : Encodes k D P) (h₀ : Close l w (D 0) R)
    (hm : Modulo l w v (Move.read (Fold.advance k) P) (Series.product (act X) M P)) :
    Modulo l w v (Series.apply (S₀ - (step₀ ⋄ L₀)) (Move.read (scale h) P))
      (Series.apply start₀ R) := by
  let B := Move.read (scale h) P
  let I := Move.read Fold.inject (D 0)
  let W := Move.read (push θ) (Move.read (scale h) (Move.read (Fold.advance k) P))
  have hs : B - I = W := sub_eq_iff_eq_add.mpr ((restart h hp).trans (add_comm _ _))
  have hi : IsIdentity l S₀ := Eventually.of_forall fun _ _ _ => rfl
  have hL : Modulo l w v (Series.apply S₀ B) B := (hi.action B).modulo v
  have hD : Modulo l w v (Series.apply (step₀ ⋄ L₀) B) (B-I) := by
    rw [hs]
    exact (((chain_apply _ _ _).trans (fixed_action (push θ) _)).modulo v).trans
      (front h hw hm).symm
  refine ((apply_sub _ _ _).symm.modulo v).trans ((hL.sub hD).trans ?_)
  rw [sub_sub_cancel]
  exact ((close_read Fold.inject h₀).trans (fixed_action _ _).symm).modulo v

private theorem deficit {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : Family ℕ X (Y →L[ℝ] E)} {K T : Family ℕ X (E →L[ℝ] E)}
    {B I : Family ℕ X E} {Q : Family ℕ X Y}
    (hK : BoundedCoeff l K)
    (hI : Close l w I (Series.apply J Q))
    (hB : Modulo l w v (Series.apply T B) (Series.apply K (B-I))) :
    Modulo l w v (Series.apply (K-T) B) (Series.apply (K ⋄ J) Q) := by
  have hD : Modulo l w v (Series.apply T B) (Series.apply K B - Series.apply K I) :=
    hB.trans ((right_diff (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) K B I).symm.modulo v)
  have hc : Close l w (Series.apply K I) (Series.apply K (Series.apply J Q)) :=
    hI.right _ hK
  refine ((apply_sub _ _ _).symm.modulo v).trans
    (((Modulo.refl v (Series.apply K B)).sub hD).trans ?_)
  rw [sub_sub_cancel]
  exact (hc.trans (chain_apply _ _ _).symm).modulo v

theorem negative_equation (h : Price θ k) (hw : PositiveScale l w)
    (hp : Encodes k D P) (h₀ : Close l w (D 0) R) (hb : BoundedCoeff l M)
    (hm : Modulo l w v P (Series.product (act X) M (Move.read (Fold.advance k) P))) :
    Modulo l w v (Series.apply (L₀ - step₀) (Move.read (scale h) P))
      (Series.apply (L₀ ⋄ start₀) R) := by
  let B := Move.read (scale h) P
  let I := Move.read Fold.inject (D 0)
  let W := Move.read (push θ) (Move.read (scale h) (Move.read (Fold.advance k) P))
  have hs : B - I = W := sub_eq_iff_eq_add.mpr ((restart h hp).trans (add_comm _ _))
  have hB : Modulo l w v (Series.apply step₀ B) (Series.apply L₀ (B-I)) := by
    rw [hs]
    exact ((fixed_action _ _).modulo v).trans (back h hw hm)
  have hI : Close l w I (Series.apply start₀ R) :=
    (close_read Fold.inject h₀).trans (fixed_action _ _).symm
  have hK : BoundedCoeff l L₀ := bounded_linear (act (G := G) X) hb
  exact deficit hK hI hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
