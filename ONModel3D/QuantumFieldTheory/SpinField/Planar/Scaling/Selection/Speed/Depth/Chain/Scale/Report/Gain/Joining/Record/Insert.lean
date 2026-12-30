module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Mask
import Mathlib.Tactic.Ring

/-! Exposing one fine input retains its private coarse output. The
private factor is exactly the one removed from the likelihood ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable [Fintype U]

theorem private_insert (K : F → Law U) (x : ↥V → F × U)
    (v : ↥V) {S : Finset Site} (hv : v.val ∉ S) :
    privateProb K x (insert v.val S) = (K (x v).1).mass (x v).2 * privateProb K x S := by
  let g (j : ↥V) := if j = v then (K (x v).1).mass (x v).2 else 1
  have hg : ∏ j, g j = (K (x v).1).mass (x v).2 := by simp [g]
  calc
    _ = ∏ j : ↥V, g j * (if j.val ∈ S then (K (x j).1).mass (x j).2 else 1) := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = v
      · subst j
        simp [g,hv]
      have he : j.val ≠ v.val := fun h => hj (Subtype.ext h)
      simp [g,he,hj]
    _ = _ := by rw [prod_mul_distrib,hg]; rfl

variable [Fintype F]

theorem exchange_log (p : Law (↥V → F)) (K : F → Law U) (x : ↥V → F × U)
    (v : ↥V) {S : Finset Site} (hv : v.val ∉ S) :
    log ((K (x v).1).mass (x v).2) + (log ((first F U).prob (tape p K) x S) -
      log ((first F U).prob (tape p K) x (insert v.val S))) =
      log (mixedMass p K (Prod.fst ∘ x) (Prod.snd ∘ x) S) -
        log (mixedMass p K (Prod.fst ∘ x) (Prod.snd ∘ x) (insert v.val S)) := by
  rw [mask,mask,Real.log_mul (mixedMass_pos ..).ne' (private_pos ..).ne',
    Real.log_mul (mixedMass_pos ..).ne' (private_pos ..).ne',
    private_insert K x v hv,Real.log_mul ((K _).positive _).ne' (private_pos ..).ne']
  ring

theorem exchange_stage (μ : Schedule) (p : Law (↥V → F)) (K : F → Law U)
    (x : ↥V → F × U) (v : ↥V) :
    log ((K (x v).1).mass (x v).2) +
      μ.change V v.val (fun S => log ((first F U).prob (tape p K) x S)) =
      μ.change V v.val (page K V p x V) := by
  rw [page_change,exchange,Schedule.change,Schedule.change]
  let a := log ((K (x v).1).mass (x v).2)
  refine (congrArg (· + _) (μ.const v.property a).symm).trans ?_
  rw [← map_add]
  exact μ.congr v.property fun _ _ hv => exchange_log p K x v hv

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
