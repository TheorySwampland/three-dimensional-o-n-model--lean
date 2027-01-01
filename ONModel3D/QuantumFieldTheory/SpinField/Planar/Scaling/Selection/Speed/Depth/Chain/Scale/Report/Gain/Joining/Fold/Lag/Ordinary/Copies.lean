module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Output

/-! Ordinary measurements have no right derivative. A single recentered transport makes all residue classes of the same bounded sequence congruent to weighted copies of its initial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}

def delta (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Flow.Seq E →L[ℝ] Flow.Seq E := 1 - Fold.delay

def copies : E →L[ℝ] Flow.Seq E := (delta E)⁻¹ʳ.comp Fold.inject

variable [CompleteSpace E]

theorem invertible : IsUnit (delta E) :=
  isUnit_one_sub_of_norm_lt_one (x := Fold.delay (E := E)) (delay_norm.trans_lt (by norm_num))

theorem copies_apply (x : E) (i : ℕ) : copies x i = (1/2:ℝ)^i • x := by
  have he : delta E (copies x) = Fold.inject x := by
    change (delta E * (delta E)⁻¹ʳ) (Fold.inject x) = _
    rw [Ring.mul_inverse_cancel _ invertible]
    rfl
  induction i with
  | zero =>
    have h := congrArg (fun z : Flow.Seq E => z 0) he
    change copies x 0 - (0:E) = x at h
    rw [sub_zero] at h
    rw [pow_zero,one_smul,h]
  | succ i ih =>
    have h := congrArg (fun z : Flow.Seq E => z (i+1)) he
    change copies x (i+1) - (1/2:ℝ) • copies x i = 0 at h
    rw [sub_eq_zero.mp h,ih,smul_smul,pow_succ']

omit [CompleteSpace E] in
theorem from_start (hw : PositiveScale l w)
    (hs : Modulo l w v P (Move.read (advance k) P)) {i : ℕ} (hi : i ≤ k) :
    Modulo l w v (Move.read (stride k 0) P) (Move.read (stride k i) P) := by
  induction i with
  | zero => exact Modulo.refl _ _
  | succ i ih =>
    have h := read_modulo (stride k i) hw hs
    have he : Move.read (stride k i) (Move.read (advance k) P) =
        Move.read (stride k (i+1)) P := by
      funext s n
      ext1 z
      exact stride_advance hi (P s n z)
    rw [he] at h
    exact (ih (Nat.le_trans i.le_succ hi)).trans h

theorem settle (hw : PositiveScale l w) (hk : k ≠ 0)
    (hs : Modulo l w v P (Move.read (advance k) P)) {i : ℕ} (hi : i ≤ k) :
    Modulo l w v (Move.read (stride k i) P) (Move.read copies (Move.read (Flow.Seq.eval 0) P)) := by
  let U := Move.read (stride k 0) P
  let V := Move.read (stride k k) P
  have he : U - Move.read Fold.delay V = Move.read Fold.inject (Move.read (Flow.Seq.eval 0) P) := by
    funext s n
    ext1 x
    change stride k 0 (P s n x) - Fold.delay (stride k k (P s n x)) = Fold.inject ((P s n x) 0)
    rw [stride_split hk,add_sub_cancel_right]
  have hv : Modulo l w v U V := from_start hw hs le_rfl
  have h := (Modulo.refl v U).sub (read_modulo Fold.delay hw hv)
  rw [he] at h
  have hu : Move.read (delta E)⁻¹ʳ (U - Move.read Fold.delay U) = U := by
    funext s n
    ext1 x
    change ((delta E)⁻¹ʳ * delta E) (U s n x) = _
    rw [Ring.inverse_mul_cancel _ invertible]
    rfl
  have hh := read_modulo (delta E)⁻¹ʳ hw h
  rw [hu] at hh
  exact (from_start hw hs hi).symm.trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
