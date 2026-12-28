module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Absorb

/-! The physical field-to-field second moment on a finite periodic
cube. The period need only exceed twice the testing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)


open NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level)
open Current.Field (work work_pos magnet magnet_pos rotor harmonic harmonic_pos)
open Current.Field.Trail (expectation duration)
open Row (ball volume volume_pos)

variable {P : Side} {L t : ℕ} {h D : ℝ}

theorem total_field (hh : 0 < h) (hp : level (N := 2) betaChi (project P) 0 h ≤ 2 * magnet h) :
    expectation (rotor P hh.le) 1 ≤ Fintype.card (Cube P) * (2 * (h * magnet h)) := by
  rw [Current.Field.Trail.total]
  simp only [Row.magnet_one,show (rotor P hh.le).f = fun _ => h from rfl,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp hh.le).trans_eq (by ring))
    (Nat.cast_nonneg _)

theorem physical (hh : 0 < h) (ht : 1 ≤ t) (hp : 2*t < P.val)
    (hm : level (N := 2) betaChi (project P) 0 h ≤ 2 * magnet h)
    (hw : work t h ≤ 1)
    (he : Entry (rotor P hh.le) (ball t) (ball ((L+1)*t)) (1 + (work t h)⁻¹) (error L))
    (hf : ∀ z : Cube P, expectation (rotor P hh.le)
      (duration (box t) (fun u => z + project P u) ^ 4) ≤ D * ((t:ℝ)^3 * harmonic h)^4) :
    squareTime P hh.le ≤ (bound (volume (L+1)) (volume L) + D / 2) * harmonic h ^ 2 := by
  let H := h * magnet h
  let W := (t:ℝ)^3
  let U := harmonic h
  let R := rotor P hh.le
  let a := trial H W U
  have hW : 0 < W := pow_pos (Nat.cast_pos.mpr ht) _
  have hH := mul_pos hh (magnet_pos hh)
  have hU := harmonic_pos hh
  have ha : 0 < a := trial_pos hH hW hU
  have hv : 0 < (Fintype.card (Cube P) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ := volume_pos L
  have h₂ := volume_pos (L+1)
  have h₃ := work_pos ht hh
  have hh' : W * H ≤ 1 := (mul_comm _ _).trans_le hw
  have hc := allowance_le (κ := volume (L+1)) h₁ hW hH hh'
  have hd := moment (cube_cover ht hp L) he h₂.le (mul_pos h₁ hW).le
    (by positivity) (error_pos L).le (error_bound L) a
  unfold squareTime
  refine normalized hH hW hU hv hc ?_
  refine (mul_le_mul_of_nonneg_left (sum_dwell_sq R hp) (mul_nonneg zero_le_two ha.le)).trans
    (hd.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))))
  · exact mul_le_mul_of_nonneg_left (total_field hh hm) (by unfold allowance; positivity)
  · have hu := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
      (dwell_fourth R t z).trans (hf z)
    rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
