module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Select
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! With one order reserved for cropping, merge the nonlinear
difference and the second trial error before rescaling. -/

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
variable {i : ℕ}

open Residual (rescale)
variable {k₁ k₂ : ℕ}

omit [Nonempty A] in
theorem merge (hy : PositiveScale l y) (hM : 1 ≤ M) (hj : n+3 ≤ j-1)
    (hb : Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) H F s) - T s) (j-1) k₂)
    (h : ∀ᶠ s in slice l y B,
      Update.Power.Bound (q (after s)) (q s) (2*M) (out j k k₁) a c (y s.1^(n+3))
        (terms hc hκ hq S j s (full (S := S) H U G s) -
          terms hc hκ hq S j s (pair (S := S) H F s))) (hc' : 0 < c) :
    ∃ d > (0:ℝ), ∃ b : ℕ, ∀ᶠ s in slice l y B,
      Update.Power.Bound (q (after s)) (q s) (2*M) (index j k k₁ k₂) b d
        (2*y s.1^(n+3)) (diff hc hκ hq S j H U G T s) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨d,hd,hb⟩ := hb (2*M) (by omega)
  have h₁ : out j k k₁ ≤ index j k k₁ k₂ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : k₂ ≤ index j k k₁ k₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hy' := scale_slice hy B
  refine ⟨min c d,lt_min hc' hd,max a b,?_⟩
  filter_upwards [h,hb,hy'.pos,hy'.zero.eventually_le_const one_pos] with s h hb hp hu
  have ht := (h.mono le_rfl h₁ (le_max_left a b) (min_le_left c d) le_rfl).add
    (hb.mono le_rfl h₂ (le_max_right a b) (min_le_right c d)
      (pow_le_pow_of_le_one hp.le hu hj)) (by omega)
  rw [sub_add_sub_cancel,← two_mul] at ht
  exact ht


theorem adjust (h : Setting ν δ hc β l y q S)
    (g : Trial hc β hκ l y hq hh S H F T j)
    (hj : n+3 ≤ j) (hM : 2 ≤ M) (hJ : 1 ≤ J) (hB : 0 < B)
    (hd : 0 < d) (hc' : 0 < c)
    (hU : ∀ᶠ s in slice l y (B+1), Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s))
    (ht : ∀ᶠ s in slice l y B, Update.Power.Bound (q (after s)) (q s) (2*M) i a c
      (2*y s.1^(n+3)) (diff hc hκ hq S j H U G T s))
    (ha : ∀ᶠ s in slice l y B, ∀ hq' : K.push (q s) = q (after s),
      ApproxShifts (hh (after s)) (positive (hq (after s)) hκ) (2*M) e
        (y s.1^(-(v:ℝ))) (y s.1^(n+3))
        (fieldError hh hκ hq (H+U) s hq' -
          summed (q (after s)) (terms hc hκ hq S j s (full (S := S) H U G s)).1)) :
    ∀ᶠ s in slice l y B, ∀ hq' : K.push (q s) = q (after s),
      ApproxShifts (hh (after s)) (positive (hq (after s)) hκ) (2*M) e
        (y s.1^(-((n+v:ℕ):ℝ))) (y s.1^2) (fieldError hh hκ hq (scaled y n U) s hq') := by
  obtain ⟨w,hw,he⟩ := g.field M hM B hB
  have hy := scale_slice h.positive B
  filter_upwards [ht,ha,he,g.converges B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    rescale hy n 7,hU.filter_mono (subinterval h.positive (le_add_of_nonneg_right zero_le_one)),
    (next_slice h.positive B).eventually hU] with s ht ha he hg hy hu ht' h₀ h₁ hq'
  have hf := ha hq'
  rw [combine_field hκ hq hJ hd h₀ h₁ hq'] at hf
  have h₃ := Residual.perturb (by omega : 1 ≤ M) hw hc' hf (he hq') ht.field hg
  have h₄ := Residual.scale_approx (by omega : 1 ≤ 2*M) h₃ (y s.1^n)⁻¹
  rw [Residual.cancel hy] at h₄
  rw [scaled_field]
  refine h₄.mono le_rfl le_rfl ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans ht')
  have hm := pow_le_pow_of_le_one hy.le hu hj
  linarith only [hm]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
