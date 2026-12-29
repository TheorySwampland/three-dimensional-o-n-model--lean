module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Marker.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Window
import Mathlib.Basic.Complex.BigOperators

/-! # The band response as an ordinary periodic product of events -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Plate (average reference)

private theorem mirror_mul (i : ZMod 2) (x y : ℂ) :
    Chess.mirror i (x*y) = Chess.mirror i x * Chess.mirror i y := by
  unfold Chess.mirror
  split <;> simp [star_mul, mul_comm]

private theorem Marks.pair_read {n L m : ℕ} (M : Marks n) (hL : 100*m < L)
    (a : Sweep.Site) (u : Chess.Slot → ℤ) (hu : ∀ i, |u i| ≤ 100*(m:ℤ))
    (hX : M.X.bar = false) (hY : M.Y.bar = false)
    (hs : Word.InCell (4*L-1) (4*L-1) a M.X.s) (ht : Word.InCell (4*L-1) (4*L-1) a M.Y.s)
    (x : ZMod (markerPeriod L).val → Flat.Layer n (markerPeriod L) (markerPeriod L)) (i : Chess.Slot) :
    (∏ b : Bool, (M.event L a u (i,b)).value x) =
      Chess.value i (Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M (u i))
        (Chess.reindex n (markerPeriod L) (markerPeriod L) (markerPeriod L) x) := by
  have hx := M.event_read hL a u hu (i,false) hX hs x
  have hy := M.event_read hL a u hu (i,true) hY ht x
  rw [Fintype.prod_bool, hx, hy]
  simp only [Marks.probe, Bool.false_eq_true, ite_false, ite_true, mul_zero, sub_zero, Int.toNat_natCast]
  rw [mul_comm]
  simp only [Chess.value, Word.pair, Chess.shot, Chess.pulse, mirror_mul]
  rfl

/-- All eight reflected cell weights agree with the corresponding sixteen
ordinary events on the cubic torus. -/
theorem Marks.average_eq_sum {n L m : ℕ} (M : Marks n) (hL : 100*m < L)
    (a : Sweep.Site) (u : Chess.Slot → ℤ) (hu : ∀ i, |u i| ≤ 100*(m:ℤ))
    (hX : M.X.bar = false) (hY : M.Y.bar = false)
    (hs : Word.InCell (4*L-1) (4*L-1) a M.X.s) (ht : Word.InCell (4*L-1) (4*L-1) a M.Y.s) :
    average (markerPeriod L) (markerPeriod L) (markerPeriod L) Finset.univ (M.event L a u) =
      ∑ x : Chess.Grid (Angular.Bits n) (4*L-1) (4*L-1) (4*L-1), Chess.massAt x *
        ∏ i : Chess.Slot, Chess.value i (Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M (u i)) x := by
  let T := markerPeriod L
  let H := 4*L-1
  have hprice : reference T T T = Chess.price H H H := by
    unfold reference Chess.price Flat.area
    change ((2*(H+1):ℕ):ℝ)*T.val*T.val*Flat.pressure =
      2*((H+1:ℕ):ℝ)*(T.val*T.val*Flat.pressure)
    push_cast
    ring
  rw [average, Plate.total, Finset.mul_sum]
  refine Fintype.sum_equiv (Chess.reindex n T T T) _ _ fun x => ?_
  have hw : ((Chess.spatial n T).path (Chess.reindex n T T T x) : ℂ) =
      ∏ t, Flat.layer n T T (x t) (x (t+1)) := by
    rw [Chess.reindex_path, Complex.ofReal_prod]
    rfl
  have he : (∏ i : Mark, (M.event L a u i).value x) =
      ∏ i : Chess.Slot, Chess.value i (Word.pair H H L n a M.X.M M.Y.M (u i)) (Chess.reindex n T T T x) := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => M.pair_read hL a u hu hX hY hs ht x i
  change _ = ((Real.exp (-(Chess.price H H H)) : ℂ) *
    ((Chess.spatial n T).path (Chess.reindex n T T T x) : ℂ)) * _
  rw [he, hprice, hw, mul_assoc]

/-- The response used by the signed sampling argument is an ordinary
event average whenever the displaced edges stay in the sampled cell. -/
theorem Marks.response_eq_average {n L m : ℕ} (M : Marks n) (hL : 100*m < L)
    (a : Sweep.Site) (c : Fin 7 → ℤ) (j : ℤ)
    (hu : ∀ i, |(Fin.cons j c : Fin 8 → ℤ) i| ≤ 100*(m:ℤ))
    (hX : M.X.bar = false) (hY : M.Y.bar = false)
    (hs : Word.InCell (4*L-1) (4*L-1) a M.X.s) (ht : Word.InCell (4*L-1) (4*L-1) a M.Y.s) :
    Chess.response (Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M) c j =
      average (markerPeriod L) (markerPeriod L) (markerPeriod L) Finset.univ
        (M.event L a (fun i => (Fin.cons j c : Fin 8 → ℤ) (Chess.slot.symm i))) := by
  let u (i : Chess.Slot) := (Fin.cons j c : Fin 8 → ℤ) (Chess.slot.symm i)
  change _ = average _ _ _ _ (M.event L a u)
  rw [M.average_eq_sum hL a u (fun i => hu (Chess.slot.symm i)) hX hY hs ht, Chess.response]
  refine Finset.sum_congr rfl fun x _ => congrArg (fun z : ℂ => Chess.massAt x * z) ?_
  rw [← Chess.slot.prod_comp (fun i =>
    Chess.value i (Word.pair (4*L-1) (4*L-1) L n a M.X.M M.Y.M (u i)) x)]
  simp only [u, Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
