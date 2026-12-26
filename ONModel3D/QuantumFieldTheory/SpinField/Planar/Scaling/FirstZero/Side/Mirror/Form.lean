module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Motion
import Mathlib.Algebra.QuadraticDiscriminant

/-! The reflection inequality holds on each dyadic lattice. Pass its
three entries to the same tail limit, then translate the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision Filter QFTInfra.Foundation
open Collision.Mirror (form Supported shift reflect reflect_shift pairing)
open Orbit (Sample Snapshot lawAt)
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {P Q : Mirror.Word}

private theorem lattice_cauchy (h : Snapshot ν S z μ U) (a : Spacing)
    (hp : Supported 0 P) (hq : Supported 0 Q) :
    form (law ν S z a) 0 P Q ^ 2 ≤
      form (law ν S z a) 0 P P * form (law ν S z a) 0 Q Q := by
  have hs : form (law ν S z a) 0 Q P = form (law ν S z a) 0 P Q := by
    simpa [pairing] using Mirror.Lattice.symmetric a h.free h.raw z [(1,Q)] [(1,P)]
  have hn (c : ℝ) : 0 ≤ form (law ν S z a) 0 P P * (c*c) +
      (2 * form (law ν S z a) 0 P Q) * c + form (law ν S z a) 0 Q Q := by
    refine (Mirror.Lattice.positive a h.free h.raw z ((hp.single c).append (hq.single 1))).trans_eq ?_
    simp only [pairing, List.singleton_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, hs]
    ring
  have hd := discrim_le_zero hn
  unfold discrim at hd
  linarith only [hd]

private theorem zero_cauchy (h : Snapshot ν S z μ U) (hp : Supported 0 P) (hq : Supported 0 Q) :
    form μ 0 P Q ^ 2 ≤ form μ 0 P P * form μ 0 Q Q := by
  have ht (W V : Mirror.Word) : Tendsto (fun j => form (lawAt ν S z j) 0 W V)
      (U.val : Filter ℕ) (𝓝 (form μ 0 W V)) :=
    (Complex.continuous_re.tendsto _).comp (h.tendsto _ _)
  exact le_of_tendsto_of_tendsto ((ht P Q).pow 2) ((ht P P).mul (ht Q Q))
    (Eventually.of_forall fun _ => lattice_cauchy h _ hp hq)

private theorem move_form (h : Snapshot ν S z μ U) (a : Point 2) (t : ℝ) (W V : Mirror.Word) :
    form μ (t + a 0) (shift a W) (shift a V) = form μ t W V := by
  have he := h.moment_translate a (W.2.map (reflect t) ++ V.1) (W.1.map (reflect t) ++ V.2)
  simpa only [form, shift, List.map_append, List.map_map, Function.comp_def, reflect_shift]
    using congrArg Complex.re he

theorem form_cauchy_on (h : Snapshot ν S z μ U) {t : ℝ} {P Q : Mirror.Word}
    (hp : Supported t P) (hq : Supported t Q) :
    form μ t P Q ^ 2 ≤ form μ t P P * form μ t Q Q := by
  let a : Point 2 := Pi.single 0 (-t)
  have ha : t + a 0 = 0 := by simp [a]
  rw [← move_form h a t P Q, ← move_form h a t P P, ← move_form h a t Q Q, ha]
  exact zero_cauchy h (ha ▸ hp.shift a) (ha ▸ hq.shift a)

theorem form_cauchy (h : Sample ν S z μ Δ U) {t : ℝ} {P Q : Mirror.Word}
    (hp : Supported t P) (hq : Supported t Q) :
    form μ t P Q ^ 2 ≤ form μ t P P * form μ t Q Q :=
  form_cauchy_on h.snapshot hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
