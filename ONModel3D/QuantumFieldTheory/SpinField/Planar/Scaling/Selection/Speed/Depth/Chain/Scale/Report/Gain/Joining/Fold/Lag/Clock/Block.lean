module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window

/-! Read a finite block of the discounted array by one bounded operator. The finite telescoping sum retains one multiplier for all coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Finset Filter Meet Selection.Path Selection.Path.Series Network
open Ordinary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {P : Family ℕ X (Flow.Seq Y)} {D : ℕ → Family ℕ X Y}

def diagonal (C : ℕ) : Y →L[ℝ] (Fin (C+1) → Y) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ Y

def block (k C : ℕ) : Flow.Seq Y →L[ℝ] (Fin (C+1) → Y) :=
  ContinuousLinearMap.pi fun d => unscale k d.val

private def primitive (k C : ℕ) : Flow.Seq Y →L[ℝ] (Fin (C+1) → Y) :=
  ContinuousLinearMap.pi fun d => ∑ j ∈ range d.val, unscale k j

theorem block_coord (hp : Encodes k D P) (C : ℕ) (d : Fin (C+1)) (s n : ℕ) (x : Fin n → X) :
    Move.read (block k C) P s n x d = D d.val s n x :=
  congrArg (fun q => q s n x) (hp.plain d.val)

private theorem primitive_coord (hp : Encodes k D P) (C : ℕ) (d : Fin (C+1))
    (s n : ℕ) (x : Fin n → X) :
    Move.read (primitive k C) P s n x d = ∑ j ∈ range d.val, D j s n x := by
  change (∑ j ∈ range d.val, unscale k j) (P s n x) = _
  rw [_root_.sum_apply]
  exact sum_congr rfl fun j _ => congrArg (fun q => q s n x) (hp.plain j)

set_option maxHeartbeats 1500000 in
theorem block_modulo (hw : PositiveScale l w) (hk : k ≠ 0) (hp : Encodes k D P)
    (hm : Modulo l w v P (Move.read (Fold.advance k) P)) (C : ℕ) :
    Modulo l w v (Move.read (block k C) P) (Move.read (diagonal C) (D 0)) := by
  let A := Move.read (primitive k C) P
  let B := Move.read (primitive k C) (Move.read (Fold.advance k) P)
  let U := Move.read (diagonal C) (D 0)
  have he : B - A + U = Move.read (block k C) P := by
    funext s n
    ext1 x
    funext d
    change B s n x d - A s n x d + D 0 s n x = _
    rw [show B s n x d = _ from primitive_coord (hp.advance hk) C d s n x,
      show A s n x d = _ from primitive_coord hp C d s n x,
      block_coord hp,← sum_sub_distrib]
    exact (congrArg (· + D 0 s n x) (sum_range_sub (fun j => D j s n x) d.val)).trans
      (sub_add_cancel _ _)
  have h : Modulo l w v B A := (Move.read_modulo (primitive k C) hw hm).symm
  have ht := (h.sub (Modulo.refl v A)).add (Modulo.refl v U)
  rw [he,sub_self,zero_add] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
