module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Total
import Mathlib.Tactic.Positivity

/-! Transfer the exact row defect of the first trial through
the small symmetric representative chosen for comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Actual.Update (average)
open Actual.Update.Power (update)
open Actual.Update.Clip (order length)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (input span)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp)
variable {i : ℕ}

set_option maxHeartbeats 1400000 in
theorem backward (h : Setting ν δ hc β l y q S) (hr : Stable ν δ)
    (z : Trial hc β hκ l y hq hh S V G Z j) (hB : 0 < B)
    (hk : 2 ≤ k)
    (hg : Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1)
      q (q ∘ after) (S := fun s => S s.1) (fun s => pair (S := S) V G s) 7 k)
    (ht : Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1)
      (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) V G s) - Z s) (j-1) i)
    (hJ : order (length j) k ≤ 2*J) (hj : n+5 ≤ j) (hd : 0 < d) (hb : 0 < b)
    (hU : ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) :
    ∃ a : ℕ, ∀ᶠ s in slice l y B,
      Cost (q s) (max (order (length j) k) i) a (y s.1^(n+3))
        (excess hc hκ hq S j (H+U) G s) := by
  let w := order (length j) k
  have hw : 2 ≤ w := hk.trans (le_max_left ..)
  obtain ⟨c,hc',hv⟩ := hg.field w hw
  obtain ⟨a,ha⟩ := hg.row
  obtain ⟨r,hr'⟩ := ht.row
  let e := min c d
  have he : 0 < e := lt_min hc' hd
  have hy := scale_slice h.positive B
  have hv' : ∀ᶠ s in slice l y B, Decays (q s) w e 1 (V s) := by
    filter_upwards [hv,hy.pos,hy.zero.eventually_le_const one_pos] with s h₀ hp hu
    exact h₀.mono le_rfl (min_le_left c d) (pow_le_one₀ hp.le hu)
  have hs' : ∀ᶠ s in slice l y B, Decays (q s) w e 1 ((H+U) s) := by
    filter_upwards [hU,hy.zero.eventually_le_const one_pos] with s h₀ hu
    exact h₀.total.mono hJ (min_le_right c d) hu
  have hz : ∀ᶠ s in slice l y B, Shifts (hh s) w b (y s.1^(-(u:ℝ)))
      (summed (q s) (V s)-summed (q s) ((H+U) s)) :=
    hU.mono fun s hs => hs.combined.mono hJ le_rfl le_rfl
  have h₁ := (eventually_all_finset (range (length j+1))).mpr fun r hr' =>
    Overlap.change (hκ := hκ) (hq := hq) h hr hB hk
      (Nat.le_of_lt_succ (mem_range.mp hr')) he hb a (n+4+1) hv' hs' hz
  refine ⟨max (fee a (length j)) r,?_⟩
  filter_upwards [h₁,ha,hr',z.row B hB,h.step le_rfl B hB,hy.pos,
    hy.zero.eventually_le_const one_pos,absorb_nat hy (Nat.lt_succ_self (n+4)) ((length j:ℝ)*2),
    absorb_nat hy (Nat.lt_succ_self (n+3)) 2] with s h₁ ha h₂ h₃ h₄ hp hu he₁ he₂
  have hF : Update.Dual.Priced (q (after s)) k a 1 (G (after s)) :=
    Update.Clip.raise ha.bound (pow_pos hp 7).le le_rfl le_rfl (pow_le_one₀ hp.le hu)
  have h₅ := total hc hκ hq V (H+U) G s h₄.1.push hk hF he₁ h₁
  have h₆ : Cost (q s) i r (y s.1^(j-1)) (excess hc hκ hq S j V G s) := by
    rw [excess,h₃,← neg_sub,← neg_one_smul ℝ]
    simpa only [abs_neg,abs_one,one_mul] using! Update.Clip.scale_cost h₂ (-1)
  have hw' := (h₅.mono (by positivity) (le_max_left _ i) (le_max_left _ r) le_rfl).add
    (h₆.mono (by positivity) (le_max_right _ _) (le_max_right _ _)
      (pow_le_pow_of_le_one hp.le hu (by omega : n+4 ≤ j-1)))
  rw [sub_add_cancel,← two_mul] at hw'
  exact hw'.mono (by positivity) le_rfl le_rfl he₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
