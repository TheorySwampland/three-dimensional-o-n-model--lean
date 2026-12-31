module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Observed
import Mathlib.Tactic.Ring

/-! Read both updates on the receiving table. Their difference consists of a charged posterior change and a predicted prefix score. -/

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

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {m s n N k l j t w a : ℕ} {p q : Marginals (Word A m)} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {B d D : ℝ} {v : Site} {f g : Word (Word A m) s → ℝ}
open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {q' : Letters A} {hq' : ∀ S x, 0 < entries q' S x}
    {u v' : Law (Word (Word A m) N)} {E : Word (Word A m × U) N → ℝ}
    {H : Word (Word A m × U) s → ℝ}

theorem Track.split_update (h : Track A r J b G)
    (hs : Image (tape v' J) (table q' hq' (box N)) (terminal (b ∘ Prod.snd)))
    (μ : Schedule) (u : Law (Word (Word A m) N)) (F : Word (Word A m) N → ℝ) :
    (Hilbert.tests q').expand (box N) (updateWord μ r u F - updateWord μ r v' F) -
      predictor (tape v' J) (b ∘ Prod.snd) hq'
        (fun x => changeAt G μ u 0 x - changeAt G μ v' 0 x) =
    predictor (tape v' J) (b ∘ Prod.snd) hq' (fun x =>
      expect (tape u J) (terminal (b ∘ Prod.snd)) (combined G μ u 0 F) x -
      expect (tape v' J) (terminal (b ∘ Prod.snd)) (combined G μ u 0 F) x) := by
  rw [predictor,predictor,(Hilbert.tests q').expand_sub]
  refine congrArg ((Hilbert.tests q').expand (box N)) (funext fun z => ?_)
  obtain ⟨x,rfl⟩ := hs.surj z
  let Y := terminal (N := N) (b ∘ Prod.snd) (X := Word A m × U)
  have hu : updateWord μ r u F (Y x) = expect (tape u J) Y (combined G μ u 0 F) x :=
    (h.value μ u 0 F x).symm
  have hv : updateWord μ r v' F (Y x) = expect (tape v' J) Y (combined G μ v' 0 F) x :=
    (h.value μ v' 0 F x).symm
  rw [Pi.sub_apply,Pi.sub_apply,← hs.expect,← hs.expect,expect_sub,expect_sub,
    expect_known _ (sees_expect _ _ _),expect_known _ (sees_expect _ _ _)]
  change updateWord μ r u F (Y x) - updateWord μ r v' F (Y x) - _ = _
  rw [hu,hv]
  unfold combined
  simp only [Y,expect_add]
  ring

theorem Relay.update (h : Relay P μ r J b G p q j s N)
    (hh : Homogeneous q') (hl : s ≤ l) (hn : 8*l+l ≤ N) (hN : N ≤ 128*l)
    (hf : Bulk P (q N) j (8*l) (3*l) 7 11 (logMass (p N)) f)
    (hv : FrameAt P (fun n => tape (q n) J) (b ∘ Prod.snd) hq' k (t+1) s n (8*l) (3*l) N)
    (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (he : Tilt P (8*l) (3*l) E H)
    (hd : Moment (tape (q N) J) j (P.err 40) (logChange (tape (p N) J) (tape (q N) J)-E))
    (hc : JetClose P t j (tape (p N) J) (tape (q N) J))
    (hL : ∀ x, |logChange (p N) (q N) x| ≤ P.H) :
    Turn P hh hq' k N (24*(t+2)+49)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (p N) (placed f N 0) - updateWord μ r (q N) (placed f N 0)) -
      predictor (tape (q N) J) (b ∘ Prod.snd) hq'
        (fun x => changeAt G μ (p N) 0 x - changeAt G μ (q N) 0 x)) := by
  rw [h.track.split_update (hv.send N)]
  have hb := h.observed hl hn hN hf
  have hz : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  have hw : StatisticalMechanics.move 0 (box s) ⊆ box N := by
    rw [Tier.move_zero]
    exact box_subset (by omega)
  refine he.drift hv hh hu hj hb (fun _ _ e => congrArg (logMass ((p N).bind (batch r.kernel))) e)
    ?_ hd ?_ hc ?_
  · intro x
    rw [tape_log]
    exact (hL _).trans (by simpa only [pow_one] using P.pow_mono (by decide : 1 ≤ 12))
  · refine ((h.center (by omega : s ≤ N)).relax (j := 40) (by decide)).dom fun x => ?_
    simp only [Pi.sub_apply,combined,placed,dite_eq_left hw]
    exact le_of_eq (congrArg abs (add_sub_add_left_eq_sub _ _ _))
  intro x
  exact P.abs_add (placed_bound (P.pow_pos _).le hf.cell N 0 (Prod.fst ∘ x))
    ((h.budget hl hn hN).change_bound le_rfl hz x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
