module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Component
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Turn the unquotiented evolutions of two signed columns into the small linear defect required by the calibrated interior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open scoped Classical RealInnerProductSpace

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

open Meet (depth)
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Actual.Overlap (Setting Stable)
open Actual.Update (average)
open Actual.Update.Dual (reading reading_apply)
open Actual.Update.Clip (order scale_cost)
open Actual.Update.Ring (input)
open Actual.Polynomial (charge)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

open Actual.Physical (Centered)
open Actual.Stream (fieldError scaled)
open Chain.Scale.Report.Gain.Carrier (summed_scale)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)

open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub)
open Actual.Update.Power (secantCost_nonneg)
variable {W : Time → Layers A} {N₀ : ℕ}

def Evolves (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (l : Filter ℕ)
    (y : ℕ → ℝ) (hq : ∀ s, Lower (q s) κ) (hh : ∀ i, Homogeneous (q i))
    (N j : ℕ) (H U : Time → Layers A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ s in slice l y B,
    ∀ ht : K.push (q s) = q (after s), Source.Bound (q (after s)) k d (y s.1^j)
      (fieldError hh hκ hq U s ht - total hc hκ hq H U N s)

theorem subtract (hy : PositiveScale l y) (hB : 0 < B)
    (hU : Local l y q 0 U) (hV : Local l y q 0 V) :
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      fieldError hh hκ hq (U-V) s ht =
        fieldError hh hκ hq U s ht - fieldError hh hκ hq V s ht := by
  obtain ⟨d,hd,hu⟩ := hU 2 le_rfl (B+1) (by positivity)
  obtain ⟨e,he,hv⟩ := hV 2 le_rfl (B+1) (by positivity)
  have h := hu.and hv
  have hsub := Residual.subinterval hy (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  filter_upwards [h.filter_mono hsub,(Residual.next_slice hy B).eventually h] with s h h' ht
  rw [fieldError,Pi.sub_apply,Pi.sub_apply,Overlap.summed_difference (lt_min hd he)
    (h'.1.mono le_rfl (min_le_left ..) le_rfl) (h'.2.mono le_rfl (min_le_right ..) le_rfl),
    Overlap.summed_difference (lt_min hd he) (h.1.mono le_rfl (min_le_left ..) le_rfl)
      (h.2.mono le_rfl (min_le_right ..) le_rfl),map_sub,fieldError,fieldError]
  abel

set_option maxHeartbeats 1500000 in
theorem evolve (h : Setting ν δ hc β l y q S) (hr : Stable ν δ) (hp : Screen ν δ)
    (hH : Local l y q 6 H) (hW : Local l y q 6 W)
    (hU : Local l y q 0 U) (hV : Local l y q 0 V)
    (h₁ : Evolves hc hκ l y hq hh N₀ j H U)
    (h₂ : Evolves hc hκ l y hq hh N₀ j W V)
    (hP : Paired l y hh j H W) (hj : n+6 ≤ j)
    (hΔ : Local l y q n (U-V)) : Forward K hκ l y hq hh n (U-V) := by
  intro k hk B hB
  obtain ⟨a,ha,hu⟩ := h₁ k hk B hB
  obtain ⟨b,hb,hv⟩ := h₂ k hk B hB
  obtain ⟨c,hc',C,hC,ht⟩ := all_terms (hκ := hκ) (hq := hq) h hr hp hH hW hU hV hΔ hP hj N₀ hk hB
  have hy := scale_slice h.positive B
  have hd := lt_min (lt_min ha hb) hc'
  refine ⟨_,hd,?_⟩
  filter_upwards [hu,hv,ht,subtract (hκ := hκ) (hq := hq) (hh := hh) (K := K) h.positive hB hU hV,
    hy.pos,hy.zero.eventually_le_const one_pos,absorb_nat hy (by omega : n+4 < n+6) (2+C)]
    with s hu hv ht hs hy hl hx hf
  have h₃ := (hu hf).mono le_rfl (min_le_left a b) le_rfl
  have h₄ := ((hv hf).mono le_rfl (min_le_right a b) le_rfl).scale (-1)
  rw [abs_neg,abs_one,one_mul,neg_one_smul] at h₄
  have h₅ := (h₃.add h₄ (by omega) (lt_min ha hb)).mono le_rfl (min_le_left _ c) le_rfl
  have h₆ := h₅.add (ht.mono le_rfl (min_le_right ..) le_rfl) (by omega) hd
  have hp₀ : y s.1^j + y s.1^j + C*y s.1^(n+6) ≤ y s.1^(n+4) := by
    rw [add_mul] at hx
    linarith only [hx,pow_le_pow_of_le_one hy.le hl hj]
  rw [hs hf]
  convert h₆.mono le_rfl le_rfl hp₀ using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
