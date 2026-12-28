module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair

/-!
# Transfer of transverse differences between reflected factors

Translation invariance moves each difference across the pairing with
a minus sign and one shift. A reflected square of order m is consequently
the absolute value of a centered difference of order 2m.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)

variable {X Y : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {i : Fin 3} {h l : ℤ} {a : Site}

theorem bounded_shift (hX : IsBoundedObservable X) (a : Site) :
    IsBoundedObservable (shift a X) := hX.translate a

theorem bounded_delta (hX : IsBoundedObservable X) (a : Site) :
    IsBoundedObservable (incr a X) := (hX.translate a).sub hX

theorem bounded_incr (hX : IsBoundedObservable X) (a : Site) (m : ℕ) :
    IsBoundedObservable ((incr a)^[m] X) := by
  induction m with
  | zero => exact hX
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.translate a).sub ih

private theorem raw_incr (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (a : Site) :
    raw ν (incr a X) Y = raw ν (shift a X) Y - raw ν X Y :=
  raw_sub ν (hX.translate a) hX hY

theorem raw_iterate (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (a : Site) (m : ℕ) :
    (fwdDiff 1)^[m] (fun j : ℕ => raw ν (shift (j • a) X) Y) 0 =
      raw ν ((incr a)^[m] X) Y := by
  have aux (l : ℕ) : (fwdDiff 1)^[l] (fun j : ℕ => raw ν (shift (j • a) X) Y) =
      (fun j : ℕ => raw ν (shift (j • a) ((incr a)^[l] X)) Y) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      funext j
      rw [fwdDiff,shift_incr,raw_incr ν (bounded_shift (bounded_incr hX a l) _) hY,
        shift_shift,add_comm a,succ_nsmul]
  rw [aux]
  simp only [zero_smul,shift_zero]

theorem pair_incr (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (h : ℤ) (ha : a i = 0) :
    pair ν i h X (incr a Y) = -pair ν i h (incr a X) (shift a Y) := by
  have hsub : flip i h (incr a Y) = flip i h (shift a Y) - flip i h Y := rfl
  have hs := pair_shift hr hX hY h ha
  unfold pair at hs ⊢
  rw [hsub,raw_comm,raw_sub ν (bounded_flip (bounded_shift hY a) _ _) (bounded_flip hY _ _) hX,
    raw_incr ν hX (bounded_flip (bounded_shift hY a) _ _) a,hs,
    raw_comm ν _ X,raw_comm ν (flip i h Y) X, neg_sub]

theorem pair_transfer (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (h : ℤ) (ha : a i = 0)
    (m : ℕ) :
    |pair ν i h X ((incr a)^[m] Y)| =
      |pair ν i h ((incr a)^[m] X) (shift (m • a) Y)| := by
  induction m generalizing X Y with
  | zero => simp only [Function.iterate_zero_apply,zero_smul,shift_zero]
  | succ m ih =>
    have hshift (j : ℕ) : shift a ((incr a)^[j] Y) = (incr a)^[j] (shift a Y) := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [Function.iterate_succ_apply',shift_incr,hj,Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply',pair_incr hr hX (bounded_incr hY _ _) _ ha,
      abs_neg,hshift,ih (bounded_delta hX a) (bounded_shift hY a),
      Function.iterate_succ_apply,shift_shift,succ_nsmul]

theorem pair_difference (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : IsBoundedObservable X) (h : ℤ) (ha : a i = 0) (m : ℕ) :
    |pair ν i h ((incr a)^[m] X) ((incr a)^[m] X)| =
      |(fwdDiff 1)^[2*m]
        (fun j : ℕ => pair ν i h (shift (((j : ℤ) - m) • a) X) X) 0| := by
  have he : (fun j : ℕ => pair ν i h (shift (((j : ℤ) - m) • a) X) X) =
      (fun j : ℕ => pair ν i h (shift (j • a) X) (shift (m • a) X)) := by
    funext j
    have ham : (m • a) i = 0 := by simp [ha]
    rw [← pair_shift hr (bounded_shift hX _) hX h ham, shift_shift,
      sub_smul, natCast_zsmul, natCast_zsmul, add_sub_cancel]
  rw [pair_transfer hr (bounded_incr hX a m) hX h ha m,
    ← Function.iterate_add_apply,← two_mul,he]
  exact congrArg abs (raw_iterate ν hX (bounded_flip (bounded_shift hX (m • a)) i h) a (2*m)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
