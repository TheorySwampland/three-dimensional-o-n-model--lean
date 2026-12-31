module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tilt
import Mathlib.Tactic.Ring

/-! Restoring one site in the finite trial gives the deletion recursion at every Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect

namespace Tilt

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (t : Tilt A) (S : Finset Site)

def density (k : ℕ) (w : Site → A) : ℝ := jet (t.pay S w) k

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem density_support (k : ℕ) : DependsOn (t.density S k) (↑(t.zone \ S) : Set Site) :=
  fun _ _ h => congrArg (fun g => jet g k) (t.pay_support S h)

theorem integrable {V : Finset Site} {f : Test A} (hf : Reads V f) (k : ℕ) :
    Integrable (fun w => f w * t.density S k w) t.base.toMeasure := by
  refine Carrier.Spin.word_integrable (V := V ∪ (t.zone \ S)) ?_ _
  intro w w' h
  exact congrArg₂ (· * ·) (hf.support (fun i hi => h i (mem_union_left _ hi)))
    (t.density_support S k (fun i hi => h i (mem_union_right _ hi)))

omit [Nonempty A] [MeasurableSingletonClass A] in
private theorem collapse (f : Test A) (x : Site) (w : Site → A) (j k : ℕ) :
    ∑ a : A, jet (t.u x a) j * (pin x a f w * t.density S k w) =
      f w * (jet (t.u x (w x)) j * t.density S k w) := by
  rw [sum_eq_single (w x)]
  · simp only [pin,ite_true]
    ring
  · intro a _ ha
    simp [pin,Ne.symm ha]
  · simp

theorem restore (x : Site) (hx : x ∉ S) (k : ℕ) {V : Finset Site} {f : Test A}
    (hf : Reads V f) :
    expect t.base (f * t.density S k) = expect t.base (f * t.density (insert x S) k) +
      ∑ l ∈ range k, ∑ a : A, jet (t.u x a) (k-l) *
        expect t.base (pin x a f * t.density (insert x S) l) := by
  let F (l : ℕ) (a : A) (w : Site → A) := jet (t.u x a) (k-l) *
    (pin x a f w * t.density (insert x S) l w)
  have hi (l : ℕ) (a : A) : Integrable (F l a) t.base.toMeasure :=
    (t.integrable _ (pin_reads hf a) l).const_mul _
  have hp (w : Site → A) :
      f w * t.density S k w = f w * t.density (insert x S) k w +
        ∑ l ∈ range k, ∑ a, F l a w := by
    have ha := t.pay_analytic (insert x S) w
    have hb := t.analytic x (w x)
    simp only [F,collapse]
    rw [density,t.pay_insert S x hx,jet_add ha (ha.mul hb),
      jet_restore ha hb (t.real x _) (t.zero x _),mul_add,mul_sum]
    rfl
  simp only [expect,Pi.mul_apply,hp]
  rw [integral_add (t.integrable _ hf k)
    (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hi l a),
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hi l a]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun a _ => hi l a]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

def removal : Removal A where
  read S k f := expect t.base (f * t.density S k)
  weight x j a := jet (t.u x a) j
  restore S x hx k _ _ hf := t.restore S x hx k hf

theorem read_eq {V : Finset Site} {f : Test A} (hf : Reads V f) (k : ℕ) :
    t.removal.read S k f = jet (t.mean S f) k := (t.jet_mean S hf k).symm

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
