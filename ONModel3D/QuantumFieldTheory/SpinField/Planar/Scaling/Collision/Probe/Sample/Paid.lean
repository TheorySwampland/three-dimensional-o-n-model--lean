module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Sample.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! A nonnegative draw of a whole list of sites preserves the price
inequality. The signed and absolute readings must use the same draw. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open QFTInfra.Foundation
open Cloud (Stage spot sample Pos Picks)
open Collision.Ring (Stack)
open Collision.Projection (Reading full)
open List (replicate)

variable {W : Peak.Windows} {n : ℕ} {G : Site → Site → ℝ} {η K u : ℝ}

theorem paid_sample {I : Type} {L : List (I →₀ ℝ)} (hl : Pos L)
    {F H : List I → Reading} (he : ∀ p, Picks L p → Paid W n G η K u (F p) (H p)) :
    Paid W n G η K u (fun P N => sample L (fun p => F p P N))
      (fun P N => sample L (fun p => H p P N)) := by
  classical
  have hd : 0 ≤ Cloud.draw L := by
    intro q
    by_cases hq : q ∈ (Cloud.draw L).support
    · have hv := Cloud.sample_nonneg hl (f := fun p => if p = q then 1 else 0)
        (fun _ _ => ite_nonneg zero_le_one le_rfl)
      rw [← Cloud.sum_draw] at hv
      simpa [Cloud.sum, mul_ite, hq] using hv
    rw [Finsupp.zero_apply, Finsupp.notMem_support_iff.mp hq]
  simpa only [Cloud.sum_draw] using
    paid_sum hd (F := F) (H := H) (fun p hp => he p (Cloud.mem_draw hp))

private theorem spot_pos (x : Point 2) (a : Stage) (k : ℕ) : Pos (replicate k (spot x a)) := by
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  exact (Cloud.cube_prob ..).1

theorem paid_of_fixed (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (a : Stage)
    (hf : ∀ p q : List Site,
      Paid W a.2 G η K u (fixed ν z S a.2 p q) (fixed ν z S.absolute a.2 p q)) :
    Paid W a.2 G η K u (full ν z S k R a) (full ν z S.absolute k R a) := by
  rw [full_eq, full_eq]
  refine paid_sample (spot_pos _ _ _) fun q _ => ?_
  refine paid_sample (spot_pos _ _ _) fun p _ => ?_
  exact paid_sample (spot_pos _ _ _) fun r _ => hf (p ++ r) q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
