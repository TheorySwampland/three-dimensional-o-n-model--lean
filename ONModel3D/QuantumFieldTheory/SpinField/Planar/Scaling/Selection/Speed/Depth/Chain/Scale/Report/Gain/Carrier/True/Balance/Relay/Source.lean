module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Likelihood
import Mathlib.Tactic.Ring

/-! Recenter the clipped fine energy as a bounded coarse expansion on the full private history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}
variable {U : Type} [Fintype U] {u v : Law (Word (Word A m) N)}
    {t l r : ℕ} {y : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Boundary.to_bulk (h : Boundary P v k n (logChange u v) (energyBlock P s H))
    (hw : Within P (combine N m)) (hr : Room m s a n N)
    (hl : ∀ x, |logChange u v x| ≤ P.H) (J : Word A m → Law U) :
    Bulk P (tape v J) k a n 8 26 (logChange (tape u J) (tape v J))
      (fun z => localBlock P m s H (Prod.fst ∘ z)) := by
  obtain ⟨Y,hY,hy,he⟩ := h
  obtain ⟨hs,ha,hm⟩ := hr.size_bound hw
  have hc : ∀ x, |localBlock P m s H x| ≤ P.H^4 := chunk_bound hm hs H
  let G := fun x : Word (Word A m) N =>
    energyBlock P s H x - bulk a (localBlock P m s H) x + Y x
  have hg (x) : |G x| ≤ P.H^7 :=
    P.abs_add (P.abs_sub (energy_bound hw H s _) (bulk_bound ha hc x)) (hy x)
  have hG : Outside n G := (hr.energy_gap P H).add hY
  refine ⟨fun x => ?_,fun x => (hc _).trans (P.pow_mono (by decide)),
    fun x => G (Prod.fst ∘ x),fun _ _ e => hG _ _ fun i hi => congrArg Prod.fst (e i hi),
    fun _ => (hg _).trans (P.pow_mono (by decide)),?_⟩
  · rw [tape_log]
    exact (hl _).trans (by simpa only [pow_one] using P.pow_mono (by decide : 1 ≤ 8))
  refine (((tape_first v J).moment _).mpr he).dom fun x => le_of_eq (congrArg abs ?_)
  simp only [G,tape_log,bulk,placed_tape]
  ring

theorem JetWindow.lower (h : JetWindow P κ y a t m N) (hn : n ≤ N) :
    JetWindow P κ y a t m n := by
  have hl : combine n m ≤ combine N m :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
  exact ⟨h.positive,h.size.lower hl,fun _ hj => h.floor _ (hj.trans hl),
    fun _ hj => h.level _ (hj.trans hl),h.log,h.ratio⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
