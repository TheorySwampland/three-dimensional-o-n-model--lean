module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reach every permitted outer radius by repeated integer division. Each intermediate prediction is matched against the same original input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

open TreeJet (Model)
open Selection.Observation.Estimate
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site} {Q : Model (↥S → A)}
    {Y : ∀ d, Placed m N j d p → Ring A S} {N₁ γ : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}

variable (s : Available w Q Y k L γ η M N₁)
    (hN : 2 ≤ N) (he : 0 ≤ η) (hM : 1 ≤ M) (hcost : 18*M ≤ exp (ε*w.q))
    (u : Placed m N j l p) (hB : 0 ≤ B) (ht : η*gross j K ≤ 1)
    {f : Fin 2 → (Y l u).Out → Direction}
    (hf : Trial Q k γ η (Y l u) X f K)
    (hm : ∀ i, (Y l u).charge.mass k γ (f i) ≤ B*unit ν L l)
include s hN he hM hcost hB ht hf hm

set_option maxHeartbeats 1600000 in
theorem path (v : Placed m N j d p) (hd : 16*l ≤ d) (hb : 1 ≤ B*unit ν L d) :
    ∃ n, w.step^n ≤ d ∧ ∃ g : Fin 2 → (Y d v).Out → Direction,
      Priced Q k γ η (Y d v) X g (3^(n+1)*K)
        (exp (2*ε*w.q)^(n+1)*B*unit ν L d) := by
  have hK := (hf.tested 0).link.left.nonneg
  have hl : 0 < l := by have := u.room.minimum; omega
  have hw : 0 < w.step := by have := w.wide; omega
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hv := Initial.position hN v
    by_cases h : d / w.step < 16*l
    · have hd' : d ≤ 16*w.step*l := by
        rw [mul_right_comm]
        exact ((Nat.div_lt_iff_lt_mul hw).mp h).le
      have h₀ := hb.trans (mul_le_mul_of_nonneg_left
        (unit_decreases w.growth (by omega : l ≤ d) L) hB)
      have h₁ : η*K ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hK
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))) he).trans ht
      refine ⟨0,by rw [pow_zero]; omega,next Q k γ w.δ (Y l u) (Y d v) f,?_⟩
      simpa only [zero_add,pow_one] using
        advance s he hM hcost u v hv hd hd' hB h₀ h₁ hf hm
    let a := d / w.step
    have ha : 16*l ≤ a := le_of_not_gt h
    have h₀ : 16*a ≤ d :=
      (Nat.mul_le_mul_right a w.wide).trans (Nat.mul_div_le d w.step)
    have h₁ : d ≤ 16*w.step*a := by
      rw [mul_right_comm]
      exact ((Nat.div_lt_iff_lt_mul hw).mp (show d/w.step < a+1 from Nat.lt_succ_self _)).le.trans
        (Nat.mul_le_mul_right _ (by omega))
    have b := Initial.reduced v (by omega : a ≤ d) (u.room.fits.trans (by omega))
    have h₂ := hb.trans (mul_le_mul_of_nonneg_left
      (unit_decreases w.growth (by omega : a ≤ d) L) hB)
    obtain ⟨n,hn,g,hg⟩ := ih a (by omega) b ha h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (grow w hB (n+1))
      (unit_pos w.growth L a).le)
    have hx := advance s he hM hcost b v hv h₀ h₁
      (hB.trans (grow w hB (n+1))) h₃ (lost w b hn he hK ht) hg.toTrial hg.mass
    refine ⟨n+1,?_,next Q k γ w.δ (Y a b) (Y d v) g,?_⟩
    · rw [pow_succ']
      exact (Nat.mul_le_mul_left _ hn).trans (Nat.mul_div_le d w.step)
    rw [pow_succ' (3:ℝ) (n+1),pow_succ' (exp _) (n+1),mul_assoc 3,mul_assoc (exp _)]
    exact hx

theorem reach (v : Placed m N j d p) (hd : 16*l ≤ d) (hb : 1 ≤ B*unit ν L d) :
    ∃ g : Fin 2 → (Y d v).Out → Direction,
      Priced Q k γ η (Y d v) X g (gross j K) (price w j B*unit ν L d) := by
  obtain ⟨n,hn,g,hg⟩ := path s hN he hM hcost u hB ht hf hm v hd hb
  refine ⟨g,hg.toForecast.raise he (gross_bound w v hn (hf.tested 0).link.left.nonneg),?_⟩
  exact fun i => (hg.mass i).trans
    (mul_le_mul_of_nonneg_right (cost_bound w v hn hB) (unit_pos w.growth ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
