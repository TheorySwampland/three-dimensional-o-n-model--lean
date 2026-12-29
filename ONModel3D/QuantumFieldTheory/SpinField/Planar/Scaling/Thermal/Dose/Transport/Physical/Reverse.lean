module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Antiunitary
public import UniqueCFT.Conformal.Modular.Inclusion.Axis

/-! A half-sided inclusion for the opposite orientation of modular time.
The modular conjugation of the larger algebra turns it into an ordinary
inclusion in the commutant, and the shift is carried back. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Diamond.Domain (TubeAxis)
open Real (exp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E}

/-- The shift of an inclusion on which the modular group of the larger
algebra acts by contractions at negative times. -/
structure Backward (h : StandardAt M Ω) (k : StandardAt N Ω) (s : Flow (Motion E)) : Prop where
  vacuum : ∀ t, s t Ω = Ω
  ratio : ∀ t, unitary (standard k.1 k.2) t * unitary (standard h.1 h.2) (-t) = s (1 - exp (-t))
  scale : ∀ t a, unitary (standard h.1 h.2) t * s a = s (exp (-t) * a) * unitary (standard h.1 h.2) t
  outer : ∀ a x, (mirror h).act (s a x) = s (-a) ((mirror h).act x)
  inner : ∀ a x, (mirror k).act (s a x) = s (-a) ((mirror k).act x)
  axis : ∃ A : TubeAxis E, ∀ (t : ℝ) x, A.act t x = s (-t) x

omit [CompleteSpace E] in
private theorem apply_mul {A B C D : Motion E} (h : A * B = C * D) (x : E) :
    A (B x) = C (D x) := DFunLike.congr_fun h x

private theorem unitary_apply (S : StandardSubspace E) (t : ℝ) (x : E) :
    unitary S t x = motion S t x := rfl

private theorem data {S R : StandardSubspace E}
    (hi : R.toClosedSubmodule ≤ S.symplComp.toClosedSubmodule) (hh : HalfSided S.symplComp R) :
    ∃ u : Flow (Motion E),
      (∀ t x, motion R (-t) (motion S (-t) x) = u (1 - exp (-t)) x) ∧
      (∀ t a x, motion S (-t) (u a x) = u (exp t * a) (motion S (-t) x)) ∧
      (∀ a x, polar S (u a x) = u (-a) (polar S x)) ∧
      (∀ a x, polar R (u a x) = u (-a) (polar R x)) ∧
      (∃ A : TubeAxis E, ∀ (t : ℝ) x, A.act t x = u t x) ∧
      ∀ Ω : E, (∀ t, motion S t Ω = Ω) → (∀ t, motion R t Ω = Ω) → ∀ t, u t Ω = Ω := by
  refine ⟨shift hi hh, fun t x => ?_, fun t a x => ?_, fun a x => ?_, shift_reflect hi hh,
    ⟨shiftAxis hi hh, shiftAxis_real hi hh⟩, fun Ω hs hr t => ?_⟩
  · have he := shift_bottom hi hh t x
    rwa [bottom, motion_complement] at he
  · have he := apply_mul (shift_scale hi hh (Real.exp_pos t) a) x
    rwa [unitary_apply, unitary_apply, Real.log_exp, motion_complement, motion_complement] at he
  · have he := shift_reflect_left hi hh a x
    rwa [polar_complement, polar_complement] at he
  · refine shift_vacuum hi hh (fun s => ?_) hr t
    rw [motion_complement]
    exact hs _

theorem backward (h : StandardAt M Ω) (k : StandardAt N Ω) (hin : N ≤ M)
    (hs : ∀ t : ℝ, 0 ≤ t → conjugate (unitary (standard h.1 h.2) (-t)) N ≤ N) :
    ∃ s, Backward h k s := by
  let J := mirror h
  let S := standard h.1 h.2
  let T := standard k.1 k.2
  have hj : J.act Ω = Ω := modularConjugation_vacuum h.1 h.2
  have k' := standard_image J k hj
  let R := standard k'.1 k'.2
  have hm (x : E) : x ∈ T.toClosedSubmodule ↔ J.act x ∈ R.toClosedSubmodule := space_iff J hj N x
  have hback (x : E) (hx : x ∈ R.toClosedSubmodule) : J.act x ∈ T.toClosedSubmodule :=
    (hm _).mpr (by rwa [J.twice])
  have hi : R.toClosedSubmodule ≤ S.symplComp.toClosedSubmodule := by
    intro x hx
    have he := polar_mem (S := S) (localSpace_mono hin Ω (hback x hx))
    exact (congrArg (· ∈ S.toClosedSubmodule.symplComp) (J.twice x)).mp he
  have hh : HalfSided S.symplComp R := by
    intro t ht x hx
    have he := (localSpace_covariant (unitary S (-t)) N Ω (J.act x)).mp (hback x hx)
    rw [show unitary S (-t) Ω = Ω from unitary_vacuum h.1 h.2 _] at he
    have hw := (hm _).mp (localSpace_mono (hs t ht) Ω he)
    have hp : J.act (motion S (-t) (J.act x)) = motion S (-t) x := by
      change polar S (motion S (-t) (polar S x)) = _
      rw [polar_motion, polar_twice]
    change J.act (motion S (-t) (J.act x)) ∈ _ at hw
    rw [hp] at hw
    rwa [motion_complement]
  obtain ⟨u, hr, hc, ho, hn, ⟨A, hA⟩, hf⟩ := data hi hh
  have hv (t : ℝ) (x : E) : J.act (motion T t x) = motion R (-t) (J.act x) := motion_image J hm t x
  have hq (x : E) : J.act (polar T x) = polar R (J.act x) := polar_image J hm x
  have hp (t : ℝ) (x : E) : J.act (motion S t x) = motion S t (J.act x) := polar_motion S t x
  have ho' (a : ℝ) (x : E) : J.act (u a x) = u (-a) (J.act x) := ho a x
  refine ⟨u.scale (-1), ⟨fun t => ?_, fun t => ?_, fun t a => ?_, fun a x => ?_, fun a x => ?_,
    A, fun t x => ?_⟩⟩
  · exact hf Ω (unitary_vacuum h.1 h.2) (unitary_vacuum k'.1 k'.2) _
  · apply LinearIsometryEquiv.ext
    intro x
    change motion T t (motion S (-t) x) = u (-1 * (1 - exp (-t))) x
    apply J.act.injective
    rw [hv, hp, hr, ho', neg_one_mul, neg_neg]
  · apply LinearIsometryEquiv.ext
    intro x
    change motion S t (u (-1 * a) x) = u (-1 * (exp (-t) * a)) (motion S t x)
    have he := hc (-t) (-1 * a) x
    rwa [neg_neg, mul_left_comm] at he
  · change J.act (u (-1 * a) x) = u (-1 * -a) (J.act x)
    rw [ho', neg_one_mul, neg_one_mul]
  · change polar T (u (-1 * a) x) = u (-1 * -a) (polar T x)
    apply J.act.injective
    rw [hq, ho', ho', hn, hq, neg_one_mul, neg_one_mul]
  · change A.act t x = u (-1 * -t) x
    rw [hA, neg_one_mul, neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
