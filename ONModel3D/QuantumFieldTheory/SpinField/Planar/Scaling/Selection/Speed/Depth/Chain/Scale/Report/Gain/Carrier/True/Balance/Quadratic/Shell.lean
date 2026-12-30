module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Calibration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded shell can absorb the energy error. Only the
interior estimate on the original law is required before changing laws. -/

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
open Real (log)

structure Sufficient (P : Precision) (k I s : ℕ) (d D : ℝ) : Prop where
  order : 2 ≤ k
  extra : (P.reserve+1)*k ≤ I
  rate : 0 < d
  size : D ≤ P.H
  tail : exp (-(d*s)) ≤ P.E^I

variable {κ : ℝ}

theorem Sufficient.le (h : Sufficient P k I s d D) : k ≤ I :=
  (Nat.le_mul_of_pos_left k (Nat.succ_pos _)).trans h.extra

theorem Sufficient.index (h : Sufficient P k I s d D) : 0 < I :=
  lt_of_lt_of_le (by have := h.order; omega : 0 < k) h.le

theorem Sufficient.later (h : Sufficient P k I s d D) (hs : s ≤ n) :
    exp (-(d*n)) ≤ P.E^I :=
  (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs)
    h.rate.le))).trans h.tail

theorem Sufficient.error (h : Sufficient P k I s d D) : exp (-(d*s)) ≤ P.E :=
  h.tail.trans (pow_le_of_le_one P.positive.le P.small h.index.ne')

theorem Sufficient.deviation (h : Sufficient P k I s d D) (hp : ∀ S x, 0 < entries p S x)
    (hf : Calibrated p I d D f) (hs : s ≤ n) (hm : 3*m ≤ 2*n) (hn : 4 ≤ n) :
    Moment (table p hp (box n)) k (P.err 2) (Relative.deviation p m n f) := by
  have he : Moment (table p hp (box n)) I (P.err 1) (Relative.deviation p m n f) := by
    refine ⟨P.err_nonneg _,(hf.tail hp m n hm hn).trans ?_⟩
    rw [Precision.err,pow_one,mul_pow]
    exact mul_le_mul (h.size.trans (le_self_pow₀ P.one h.index.ne')) (h.later hs)
      (Real.exp_pos _).le (P.pow_pos I).le
  have hr : 0 < P.err 1 := mul_pos (P.pow_pos _) P.positive
  exact (he.lower hr (by have := h.order; omega : 0 < k) h.le).mono (P.err_increase (by norm_num) 1)

def shell (P : Precision) (p : Letters A) (m n : ℕ) (f : ∀ r, Word A r → ℝ) (x : Word A n) :=
  Spin.cut (P.H^5) (boundary p (box n) (box m) (energy f n) (project sdiff_subset x))

theorem entry_small (hκ : 0 < κ) (hp : Lower p κ) (hL : loss κ V ≤ P.H) (x : ↥V → A) :
    |log (entries p V x)| ≤ P.H := by
  obtain ⟨ha,hb⟩ := Meet.Taylor.floor_log hκ hp V x
  rw [abs_of_nonpos hb]
  exact (neg_le.mp ha).trans ((le_add_of_nonneg_left zero_le_two).trans hL)

theorem Sufficient.shell (h : Sufficient P k I s d D) (hp : ∀ S x, 0 < entries p S x)
    (hh : Homogeneous p) (hκ : 0 < κ) (hl : Lower p κ) (hL : loss κ (box n) ≤ P.H)
    (hf : Calibrated p I d D f) (hs : s ≤ n) (hm : 3*m ≤ 2*n) (hn : 4 ≤ n)
    (hw : Within P n) :
    Moment (table p hp (box n)) k (P.err 4)
      (fun x => log (entries p (box n) x) - energy (stub P f s) n x - Balance.shell P p m n f x) := by
  have h₁ := h.deviation hp hf hs hm hn
  have hk : 0 < k := by have := h.order; omega
  have h₂ := energy_error hp hh hk h.rate h.size
    (hf.decays.mono (h.extra.trans (by omega)) le_rfl le_rfl) h.error hw
  let W := fun x => log (entries p (box n) x) - energy (stub P f s) n x
  have h₃ (x) : |W x| ≤ P.H^5 := P.abs_sub (i := 1) (j := 4)
    (by rw [pow_one]; exact entry_small hκ hl hL x) (energy_bound hw f s x)
  refine Moment.cap (f := W)
    (g := fun x => boundary p (box n) (box m) (energy f n) (project sdiff_subset x)) ?_ h₃
  refine (h₁.join h₂ hk).dom fun x => le_of_eq (congrArg abs ?_)
  simp only [W,Relative.deviation,remainder]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
