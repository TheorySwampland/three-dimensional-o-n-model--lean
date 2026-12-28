module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection
import Mathlib.Algebra.QuadraticDiscriminant

/-! Reflection Cauchy for thermal limits. The origin plane is an
exact mirror on every mesh. The other planes are obtained by
translation only after the limit of all three entries is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open Collision.Mirror (form Supported shift reflect reflect_shift pairing)
open Collision.Mirror.Lattice (pairing_eq continuous_linear reads_linear kernel_symm
  form_eq continuous_read)
open FirstZero.Return (Tail)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
  {P Q : Mirror.Word}

private theorem lattice_cauchy {ν : State} (h : Active ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) (hp : Supported 0 P) (hq : Supported 0 Q) :
    form (law ν S z a) 0 P Q ^ 2 ≤
      form (law ν S z a) 0 P P * form (law ν S z a) 0 Q Q := by
  have hr := h.regular.reflection
  have hs : form (law ν S z a) 0 Q P = form (law ν S z a) 0 P Q := by
    rw [form_eq hS z a,form_eq hS z a]
    exact kernel_symm hr.cubic (continuous_read hS z a Q) (continuous_read hS z a P)
  have hn (c : ℝ) : 0 ≤ form (law ν S z a) 0 P P * (c*c) +
      (2 * form (law ν S z a) 0 P Q) * c + form (law ν S z a) 0 Q Q := by
    have hv := (hp.single c).append (hq.single 1)
    obtain ⟨r,hl⟩ := (reads_linear a hS z hv).exists
    have ht := ((timeReflection_of_axis (hr.axis 0 0)).complex hr.cubic r _
      (continuous_linear a hS z _) hl).2
    refine ht.trans_eq ((pairing_eq a hS z hr.cubic _ _).symm.trans ?_)
    simp only [pairing,List.singleton_append,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,hs]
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
    (Eventually.of_forall fun j => lattice_cauchy (h.free j) h.raw z _ hp hq)

private theorem move_form (h : Snapshot ν S z μ U) (a : Point 2) (t : ℝ) (W V : Mirror.Word) :
    form μ (t + a 0) (shift a W) (shift a V) = form μ t W V := by
  have he := h.moment_translate a (W.2.map (reflect t) ++ V.1) (W.1.map (reflect t) ++ V.2)
  simpa only [form, shift, List.map_append, List.map_map, Function.comp_def, reflect_shift]
    using congrArg Complex.re he

theorem Snapshot.form_cauchy (h : Snapshot ν S z μ U) {t : ℝ} {P Q : Mirror.Word}
    (hp : Supported t P) (hq : Supported t Q) :
    form μ t P Q ^ 2 ≤ form μ t P P * form μ t Q Q := by
  let a : Point 2 := Pi.single 0 (-t)
  have ha : t + a 0 = 0 := by simp [a]
  rw [← move_form h a t P Q, ← move_form h a t P P, ← move_form h a t Q Q, ha]
  exact zero_cauchy h (ha ▸ hp.shift a) (ha ▸ hq.shift a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
