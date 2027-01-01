module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Replace the field on both sides of a nonlinear equation.
The input change travels through the full response. The second
trial supplies the estimate on its own defect. -/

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
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts NormLE)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
variable {i : ℕ}

set_option maxHeartbeats 1800000 in
theorem forward (h : Setting ν δ hc β l y q S) (hr : Stable ν δ)
    (hp : Potential.Screen ν δ) (hg : Potential.Gauge ν δ)
    (z : Trial hc β hκ l y hq hh S V G Z j) (hM : 2 ≤ M) (hB : 0 < B) :
    ∃ I : ℕ, ∀ {J : ℕ}, I ≤ J → ∀ {d b : ℝ} {u n : ℕ} {U H : Time → Layers A},
    n+5 ≤ j → 0 < d → 0 < b →
    (∀ᶠ s in slice l y (B+1), Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) →
    ∃ e > (0:ℝ), ∃ v : ℕ, ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      ApproxShifts (hh (after s)) (positive (hq (after s)) hκ) (2*M) e
        (y s.1^(-(v:ℝ))) (y s.1^(n+3))
        (fieldError hh hκ hq (H+U) s ht -
          summed (q (after s)) (terms hc hκ hq S j s (full (S := S) H U G s)).1) := by
  obtain ⟨I,hI,hI'⟩ := transport hr hp hg m (orders j) M (by omega)
  refine ⟨I+M,?_⟩
  intro J hJ d b u n U H hj hd hb hU
  obtain ⟨_,_,hz⟩ := z.small
  obtain ⟨_,_,h₀⟩ := z.high
  obtain ⟨a,ha,hv⟩ := (hz B hB).field I hI
  obtain ⟨c,hc',h₁⟩ := (h₀ B hB).field (2*M) (by omega)
  obtain ⟨w,hw,h₂⟩ := z.field M hM B hB
  obtain ⟨e,he,C,hC,ht⟩ := hI' (min a d) (lt_min ha hd) b hb
  refine ⟨min e b,lt_min he hb,u+1,?_⟩
  have hy := scale_slice h.positive B
  have hbound := absorb hy (show -((u+1:ℕ):ℝ) < -(u:ℝ) by push_cast; linarith) (2*(C+1))
  filter_upwards [hv,h₁,h₂,z.converges B hB,h.step le_rfl B hB,
    hU.filter_mono (subinterval h.positive (le_add_of_nonneg_right zero_le_one)),
    (next_slice h.positive B).eventually hU,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (by omega : n+3 < j-1) 4,hbound]
    with s hv h₁ h₂ hz hs hu hu' hy' hl hm hn hq'
  have hV : Decays (q s) I a (y s.1^7) (V s) := hv
  have h₃ := ht hc (positive (hq s) hκ) (positive (hq (after s)) hκ) (hh (after s)) hs.1
    (hV.mono le_rfl (min_le_left ..) (pow_le_one₀ hy'.le hl))
    (hu.total.mono (by omega) (min_le_right ..) hl) _ (Real.rpow_pos_of_pos hy' _)
    (hu.combined.mono (by omega) le_rfl le_rfl)
  have h₄ := Residual.shift_sub (by omega : 1 ≤ M) (lt_min he hb)
    (h₃.mono le_rfl (min_le_left ..) le_rfl)
    (hu'.combined.mono (by omega) (min_le_right ..) le_rfl)
  have h₅ := Residual.norm_bound (positive (hq (after s)) hκ) (by omega : 1 ≤ M) hw (h₂ hq')
  have h₆ := Residual.norm_difference (positive (hq (after s)) hκ) (by omega : 1 ≤ M) hc'
    (H := (terms hc hκ hq S j s (pair (S := S) V G s)).1) h₁ hz
  refine (ApproxShifts.of_layers (ε := 2*y s.1^j + 2*y s.1^(j-1)) (positive (hq (after s)) hκ) (by omega) (lt_min he hb)
    h₄ ?_).mono le_rfl ?_ ?_
  · convert h₅.sub h₆ (by omega) using 1
    simp only [fieldError,terms,Polynomial.pieces,Prod.fst_sum,Polynomial.nonlinear,Update.Power.update,
      pair,full,Pi.add_apply,stage,map_sub]
    abel
  · rw [mul_assoc,add_mul,one_mul] at hn
    exact hn
  linarith only [hm,pow_le_pow_of_le_one hy'.le hl (Nat.sub_le j 1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
