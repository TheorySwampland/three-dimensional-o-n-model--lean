module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same geometric schedule applies when any of its side
readings is obtained as a limit of circular shoulders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Strip

open Metric Real Set Pivot
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {D W : Set ℂ} {r l s g C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H}

variable (p : Pivot.Strip D W r l s g) (h : Orbit.Route D r l g)
    (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hd : Seam (planeNet G.net) (frontier D)) (hw : Seam (planeNet G.net) (frontier W))
    (hu : Seam (planeNet G.net) (frontier (sector D r l)))
    (hc : Pivot.Uniform x (planeNet G.net) C)

include p h m hr v hd hw hu hc

theorem cost (hC : 0 ≤ C) :
    sweepCost x (planeNet G.net) D W (cone s g) r l ≤ ENNReal.ofReal ((10^15 * log (exp 1/g))*C) := by
  let n := count g
  have hm : Antitone (fun t : ℝ => planeNet G.net (Pivot.strip D W r l t)) := fun _ _ h => m.planar.isotone (strip_anti _ _ _ _ h)
  have hn := position_small p.size p.positive
  have hp := (position_mem p.size.1 0).2
  have ht := (position_mem p.size.1 0).1
  have hi : ∀ j < n,
      planeNet G.net (Pivot.strip D W r l (position r j)) ≤ planeNet G.net (Pivot.strip D W r l (position r (j+1))) := fun j _ =>
    hm (by rw [position_succ]; linarith only [(position_mem p.size.1 j).1])
  have hj := monotone_nat_of_le_succ (f := fun j => planeNet G.net (Pivot.strip D W r l (position r j))) fun j =>
    hm (by rw [position_succ]; linarith only [(position_mem p.size.1 j).1])
  unfold sweepCost
  rw [← strip_end,← p.start]
  have ha : Apart (planeNet G.net (Pivot.strip D W r l 0)) (planeNet G.net (watch D W (cone s g) r l)) :=
    m.planar.locality (Pivot.Strip.far (D := D) (W := W) (r := r) (l := l) (s := s) (g := g) 0)
  refine (chargeAt_subadditive v.unit ha (hm (show position r 0 ≤ r by
    linarith only [hp,p.size.1])) (hm ht.le)).trans ?_
  refine (add_le_add
      (Orbit.Strip.pay_end p h m hr v hd hw hu hc)
      ((chargeAt_subadditive v.unit ha (hj (Nat.zero_le n)) (hm hn.1.le)).trans
        (add_le_add ((Tip.partition (n := n) (Y := planeNet G.net (watch D W (cone s g) r l))
          (P := fun j => planeNet G.net (Pivot.strip D W r l (position r j))) v
          (m.planar.locality (Pivot.Strip.far _)) hi).trans (Finset.sum_le_sum fun j _ =>
            Orbit.Strip.pay_step p h m hr v hd hw hu hc j))
          (Orbit.Strip.pay_last p h m hr v hd hw hu hc hn)))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) hC,
    ← ENNReal.ofReal_add hC (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh := count_le (show g ∈ Ioc (0:ℝ) 1 from
    ⟨p.positive,by linarith only [p.inside,p.small,p.size.2]⟩)
  unfold n
  linarith only [mul_le_mul_of_nonneg_right hh hC]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Strip
end
