module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Band
import Mathlib.Tactic.Ring

/-! The terminal log probability has a local expansion on a much shorter scale than the interior radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Real (log exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {F U A : Type} [Fintype F] [Fintype U] [Fintype A]
    [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s n N k l j : ℕ} {p q : Marginals F} {J : F → Law U}
    {b : U → A} {G : Book F U} {μ : Schedule} {r : Route A F}
    {B a d D : ℝ} {v : Site} {f g : Word F s → ℝ}

theorem Relay.changes (h : Relay P μ r J b G p q k s N)
    (hl : s ≤ l) (hn : 8*l+l ≤ N) (hN : N ≤ 128*l) :
    Bulk P (tape (q N) J) k (8*l) (3*l) 3 9
      (fun x => ∑ v ∈ box N, changeAt G μ (p N) v x) (changeAt G μ (p s) 0) := by
  have hb := h.budget hl hn hN
  obtain ⟨Y,hY,hy,he⟩ := hb.changes.split
  refine ⟨hb.changes.whole,fun x => ?_,Y,hY,hy,?_⟩
  · exact (hb.change_bound (by omega : s ≤ N) (Critical.mem_box_norm.mpr (by simp)) x).trans
      (P.pow_mono (by decide))
  have hw := Moment.total (box (8*l)) h.pos (h.within.lower (by omega : 8*l ≤ N)).volume
    (F := fun v x => carriedChange μ G p N v l x - carriedChange μ G p N v s x)
    (fun v hv => h.descent hl (by omega) (move_inside hv hn))
  refine (he.join hw h.pos).dom fun x => le_of_eq (congrArg abs ?_)
  unfold carriedChange bulk
  rw [sum_sub_distrib]
  ring

theorem Relay.observed (h : Relay P μ r J b G p q k s N)
    (hl : s ≤ l) (hn : 8*l+l ≤ N) (hN : N ≤ 128*l)
    (hf : Bulk P (q N) k (8*l) (3*l) 7 11 (logMass (p N)) f) :
    Bulk P (tape (q N) J) k (8*l) (3*l) 8 12
      (fun x => logMass ((p N).bind (batch r.kernel)) (lastWord b x))
      (combined G μ (p s) 0 f) := by
  have he : (fun x => logMass ((p N).bind (batch r.kernel)) (lastWord b x)) =
      (fun x : Word (F × U) N => logMass (p N) (Prod.fst ∘ x) +
        ∑ v ∈ box N, changeAt G μ (p N) v x) := by
    funext x
    rw [show (∑ v ∈ box N, changeAt G μ (p N) v x) = _ from h.track.telescope μ (p N) x]
    unfold logMass
    ring
  rw [he]
  have ha := (h.changes hl hn hN).relax (by decide : 3 ≤ 7) (by decide : 9 ≤ 11)
  obtain ⟨Y,hY,hy,h₁⟩ := hf.split
  obtain ⟨Z,hZ,hz,h₂⟩ := ha.split
  have hw := ((tape_first (q N) J).moment _).mpr h₁
  refine ⟨fun x => P.abs_add (hf.whole _) (ha.whole x),
    fun x => P.abs_add (hf.cell _) (ha.cell x),fun x => Y (Prod.fst ∘ x) + Z x,
    fun x y e => congrArg₂ (· + ·) (hY _ _ fun i hi => congrArg Prod.fst (e i hi)) (hZ x y e),
    fun x => P.abs_add (hy _) (hz x),?_⟩
  refine (hw.join h₂ h.pos).dom fun x => le_of_eq (congrArg abs ?_)
  have ht (v : Site) : placed (combined G μ (p s) 0 f) N v x =
      placed f N v (Prod.fst ∘ x) + placed (changeAt G μ (p s) 0) N v x := by
    unfold placed
    split
    · rfl
    exact (add_zero _).symm
  simp only [bulk,ht,sum_add_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
