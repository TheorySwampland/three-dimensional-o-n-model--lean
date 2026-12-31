module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Response
import Mathlib.Tactic.Ring

/-! The log mass of the terminal word has a bulk expansion on the
receiving history with the charged local potential as its cell. -/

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
    {P : Precision} {s N k : ℕ} {p q : Marginals F} {J : F → Law U}
    {b : U → A} {G : Book F U} {μ : Schedule} {r : Route A F}
    {B a d D : ℝ} {v : Site} {f g : Word F s → ℝ}

theorem ScreenBudget.change_bound (h : ScreenBudget P μ r J b G p q k s N)
    {n : ℕ} (hn : n ≤ N) (hv : v ∈ box n) (x : Word (F × U) n) :
    |changeAt G μ (p n) v x| ≤ P.H^2 :=
  (μ.change_bound hv (h.cap n hn x _)).trans
    (by simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1)

theorem ScreenBudget.changes (h : ScreenBudget P μ r J b G p q k s N) :
    Bulk P (tape (q N) J) k (8*s) (3*s) 3 8
      (fun x => ∑ v ∈ box N, changeAt G μ (p N) v x) (changeAt G μ (p s) 0) := by
  let S := box N \ box (8*s)
  let H := fun x => ∑ v ∈ S, exteriorPart G μ (p N) s v x
  have hs : 8*s ≤ N := by have := h.size; omega
  have ha : (S.card:ℝ) ≤ P.H :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans h.within.volume
  refine ⟨fun x => P.sum_bound (box N) h.within.volume
    (fun v hv => h.change_bound le_rfl hv x),fun x => ?_,H,?_,fun x => ?_,?_⟩
  · exact (h.change_bound (by omega : s ≤ N) (Critical.mem_box_norm.mpr (by simp)) x).trans
      (P.pow_mono (by decide))
  · exact fun x y e => sum_congr rfl fun v hv => (h.far hv).2.1 x y e
  · exact P.sum_bound S ha fun v hv => (h.far hv).2.2 x
  have h₁ := Moment.total (box (8*s)) h.pos (h.within.lower hs).volume (fun _ hv => h.near hv)
  have h₂ := Moment.total S h.pos ha (fun _ hv => (h.far hv).1)
  refine (h₁.join h₂ h.pos).dom fun x => le_of_eq (congrArg abs ?_)
  unfold H S bulk
  rw [sum_sub_distrib,sum_sub_distrib,sum_sdiff_eq_sub (box_subset hs),sum_sdiff_eq_sub (box_subset hs)]
  ring

theorem ScreenBudget.observed (h : ScreenBudget P μ r J b G p q k s N)
    (hw : Within P (16*s))
    (hf : Bulk P (q N) k (16*s) (3*s) 7 27 (logMass (p N)) f) :
    Bulk P (tape (q N) J) k (8*s) (3*s) 16 64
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
  exact (((hf.shrink hw).tape J).add (h.changes.relax (by decide) (by decide)) h.pos).relax
    (by decide) (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
