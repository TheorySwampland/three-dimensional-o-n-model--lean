module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Bulk
import Mathlib.Tactic.Ring

/-! Read the bounded expansion of a calibrated log probability
on the grouped words. Both expansions then hold under the receiving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Feedback (summed)
open Tier (Slim lo)
open Filter
open scoped Topology
variable {f g : ∀ r, Word A r → ℝ} {X Y Z : Hilbert p}

open Critical.Cut (box_subset)
variable {s m I : ℕ}

open Meet.Taylor (loss)
open Carrier.Relative (Calibrated)
open Recovery.Layer.Band.Tree (group combine)
open Real (log)

variable {X₀ : Type} [Fintype X₀] {a : ℕ}
    {u v : Law (Word X₀ N)} {F G : Word X₀ N → ℝ} {g₀ h₀ : Word X₀ s → ℝ}

def localBlock (P : Precision) (m s : ℕ) (f : ∀ r, Word A r → ℝ) :=
  chunk m (trimmed P f s)

def logMass (u : Law (Word X₀ N)) (x : Word X₀ N) := log (u.mass x)

theorem Room.interior (h : Room m s a n N) : combine a m ≤ combine N m := by
  have := h.inner
  omega

theorem Room.size_bound (h : Room m s a n N) (hw : Within P (combine N m)) :
    Within P s ∧ Within P a ∧ Within P m := by
  have hs : s ≤ combine N m := by have := h.cutoff; omega
  have ha : a ≤ combine a m := by have := child_room m a; omega
  exact ⟨hw.lower hs,hw.lower (ha.trans h.interior),hw.lower (Nat.le_add_left _ _)⟩

theorem log_bulk {κ : ℝ} (h : Sufficient P k I s d D) (hr : Room m s a n N)
    (hw : Within P (combine N m)) (hL : loss κ (box (combine N m)) ≤ P.H)
    (hκ : 0 < κ) (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (hl : Lower p κ) (hf : Calibrated p I d D f) :
    Bulk P (blockTable p hp m N) k a n 7 4 (logMass (blockTable p hp m N))
      (localBlock P m s f) := by
  obtain ⟨hs,ha,hm⟩ := hr.size_bound hw
  refine ⟨fun x => ?_,fun x => ?_,rim P p f s a,hr.rim P p f,rim_bound P p f hw hs ha,?_⟩
  · exact (entry_small hκ hl hL ((group A N m).symm x)).trans (by
      simpa only [pow_one] using P.pow_mono (by decide : 1 ≤ 7))
  · exact (chunk_bound hm hs f x).trans (P.pow_mono (by decide))
  rw [← (block_image p hp m N).moment]
  have he := h.shell hp hh hκ hl hL hf (by have := hr.cutoff; omega)
    hr.inner hr.size hw
  refine he.dom fun x => le_of_eq (congrArg abs ?_)
  simp only [logMass,blockTable,rim,Equiv.symm_apply_apply,bulk,localBlock]
  ring

theorem log_bulk_transfer {e : ℕ} (hp : Bulk P u k a n 7 4 (logMass u) g₀)
    (hq : Bulk P v k a n 7 4 (logMass v) h₀)
    (hk : 0 < k) (ha : Within P a) (ht : Parcel P u v k e) :
    Bulk P v k a n 7 (e+11) (logMass u) g₀ ∧
    Bulk P v k a n 8 (e+12) (logChange u v) (fun y => g₀ y - h₀ y) := by
  have hx := (hp.transfer hk ha ht).relax le_rfl (by omega : max 4 (7+3+e)+1 ≤ e+11)
  have he : logChange u v = fun x => logMass u x - logMass v x := funext fun x =>
    Real.log_div (u.positive x).ne' (v.positive x).ne'
  rw [he]
  exact ⟨hx,hx.sub (hq.relax le_rfl (by omega)) hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
