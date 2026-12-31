module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Result

/-! From local predictions to increments. At the retained radius the
truncated potential is exactly the prediction on that box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

open Critical.Cut (box_subset)

def drop (x : Word A (r+1)) : Word A r := project (box_subset (Nat.le_succ r)) x

def increments (F : LocalArray A) (v : Site) : Layers A
  | 0 => F v 0
  | r+1 => fun x => F v (r+1) x - F v r (drop x)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem recover (F : LocalArray A) (v : Site) (n : ℕ) (z : Site → A) :
    partialField (increments F v) n z = F v n ((box n).restrict z) := by
  unfold partialField
  induction n with
  | zero => rw [sum_range_one,increments]
  | succ n ih =>
    rw [sum_range_succ,ih,increments]
    exact add_sub_cancel _ _

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem area_increments (F : LocalArray A) (v : Site) (L n : ℕ) (x : Word A R) :
    area (increments F) v L n x =
      ∑ i ∈ box n, F (v+i) (3*L) (Reflect.slice i (3*L) x) := by
  unfold area
  exact sum_congr rfl fun _ _ => recover _ _ _ _

variable {ι : Type*} {l : Filter ι} {q : ι → Table A} {Y : ι → LocalArray A}

def Stable (l : Filter ι) (q : ι → Table A) (Y : ι → LocalArray A)
    (k : ℕ) (d D : ℝ) : Prop :=
  ∀ (v : Site) (r : ℕ), ∀ᶠ i in l,
    (∀ x, 0 ≤ q i v r x) ∧
    (∀ x, 0 < q i v r x → |increments (Y i) v r x| ≤ 2*exp (d*r)) ∧
    ∑ x, q i v r x * |increments (Y i) v r x| ≤ D*exp (-(d*k*r))

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
