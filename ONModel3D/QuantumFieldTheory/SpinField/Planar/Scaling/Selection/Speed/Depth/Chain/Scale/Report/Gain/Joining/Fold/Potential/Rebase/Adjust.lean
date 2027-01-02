module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Bias
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the uncentered column and the genuine forward defect on the same next letter on every moving interval. The true transferred layer and its centered canonical representative retain the required smallness and all rotation symmetries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory NonGaussian
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects Route zeroMean zeroMean_decays
  zeroMean_sum zeroMean_mean sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule NormLE slim_layers)
open Actual.Update (Layers Invariant)
open Actual.Update.Ring (Step input input_le input_two)
open Actual.Residual (slice after Rep scale_slice time_limit next_slice absorb_nat)
open Actual.Overlap (Setting)
open Actual.Stream (fieldError)
open Actual.Physical (Centered)
open Exact (Local Paired Normal Evolves)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ s, Lower (p s) κ} {hq : ∀ s, Lower (q s) κ}
    {hh : ∀ i, Homogeneous (q i)} {hhp : ∀ i, Homogeneous (p i)}
    {H V P U T : Time → Layers A} {k n j : ℕ} {B : ℝ}

section

def raw (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (n : ℕ) (H U : Time → Layers A) (s : Time) :=
  U (after s) - Actual.Whitney.column hc hq hκ n H U s

omit [Nonempty A] in
theorem room (h : Local l y q n H) (hy : PositiveScale l y) (hk : 2 ≤ k) (hB : 0 < B) :
    ∃ e > (0:ℝ), ∀ᶠ s in slice l y B, Decays (q s) k e 1 (H s) := by
  simpa only [pow_zero] using (h.lower hy (Nat.zero_le n)) k hk B hB

variable (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hU : Local l y q 6 U)

include h he hH hU

theorem column_price (hk : 2 ≤ k) (hB : 0 < B) (n : ℕ) :
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l y B,
      Decays (q (after s)) k e C (Actual.Whitney.column hc hq hκ n H U s) := by
  obtain ⟨a,ha,h₁⟩ := room hH h.positive (order_two k n) hB
  obtain ⟨b,hb,h₂⟩ := room hU h.positive (order_two k n) hB
  obtain ⟨e,h₀,C,hC,ht⟩ := price (A := A) he m n k (by omega) (lt_min ha hb)
  refine ⟨e,h₀,C,hC,?_⟩
  filter_upwards [h.step le_rfl B hB,h₁,h₂] with s hs h₁ h₂
  exact (ht hc (positive (hq s) hκ) (positive (hq (after s)) hκ) hs.1
    (h₁.mono le_rfl (min_le_left ..) le_rfl) (h₂.mono le_rfl (min_le_right ..) le_rfl)).1

theorem raw_price (hk : 2 ≤ k) (hB : 0 < B) (n : ℕ) :
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l y B,
      Decays (q (after s)) k e C (raw hc hκ hq n H U s) ∧
      summed (q (after s)) (raw hc hκ hq n H U s) =
        summed (q (after s)) (U (after s)) - summed (q (after s)) (Actual.Whitney.column hc hq hκ n H U s) := by
  obtain ⟨a,ha,C,hC,h₁⟩ := column_price (hq := hq) (hκ := hκ) h he hH hU hk hB n
  obtain ⟨b,hb,h₂⟩ := room hU h.positive hk (by positivity : 0 < B+1)
  refine ⟨min a b,lt_min ha hb,1+C,by positivity,?_⟩
  filter_upwards [h₁,(next_slice h.positive B).eventually h₂] with s h₁ h₂
  have hx := h₁.mono le_rfl (min_le_left a b) le_rfl
  have hy := h₂.mono le_rfl (min_le_right a b) le_rfl
  exact ⟨decays_sub (by omega) hy hx,Overlap.summed_difference (lt_min ha hb)
    (hy.mono hk le_rfl (le_add_of_nonneg_right hC.le))
    (hx.mono hk le_rfl (le_add_of_nonneg_left zero_le_one))⟩

end

section

def moved (p q : Time → Letters A) (U : Time → Layers A) (s : Time) :=
  sharpen (p s) (q s) (U s)

def fixed (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ) (U : Time → Layers A) (s : Time) :=
  Change.adjusted (positive (hq s) hκ) (U s)

omit [Nonempty A] in
theorem moved_local (hκ : 0 < κ) (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (hy : PositiveScale l y) (hU : Local l y p 7 U) : Local l y q 6 (moved p q U) := by
  intro k hk B hB
  obtain ⟨a,ha,h⟩ := hU k hk B hB
  refine ⟨a,ha,?_⟩
  filter_upwards [h,absorb_nat (scale_slice hy B) (by decide : 6 < 7) 2] with s hs ht
  exact (sharpen_decays (positive (hp s) hκ) (positive (hq s) hκ)
    (by omega) hs).mono le_rfl le_rfl ht

omit [Nonempty A] in
theorem fixed_local (hp : ∀ s, Lower (p s) κ) (hy : PositiveScale l y)
    (hU : Local l y p 7 U) : Local l y q 6 (fixed hκ hq (moved p q U)) := by
  intro k hk B hB
  obtain ⟨a,ha,h⟩ := hU (2*k) (by omega) B hB
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [h,absorb_nat (scale_slice hy B) (by decide : 6 < 7)
    (4*Source.factor a)] with s hs ht
  have hu := sharpen_decays (positive (hp s) hκ) (positive (hq s) hκ) (by omega) hs
  exact (Change.adjust_price (positive (hq s) hκ) ha (by omega) hu).mono
    (by omega) le_rfl ((le_of_eq (by ring)).trans ht)

omit [Nonempty A] in
theorem fixed_normal (h : Setting ν δ hc β l y q S) (h' : Setting ν δ hc β l y p S)
    (hU : Local l y p 7 U) (hn : Normal β hκ l y hp U) :
    Normal β hκ l y hq (fixed hκ hq (moved p q U)) := by
  intro B hB
  obtain ⟨a,ha,h₁⟩ := hU 2 le_rfl B hB
  filter_upwards [h.step le_rfl B hB,h'.step le_rfl B hB,h₁,hn B hB] with s hs ht h₁ hn
  refine Change.adjust_invariant (positive (hq s) hκ) hs.2.1 h.respects ha
    (sharpen_decays (positive (hp s) hκ) (positive (hq s) hκ) (by decide) h₁) ?_
  intro r a x
  simp only [moved,sharpen,Chain.Scale.Report.Gain.Interior.sharp,
    Chain.Scale.Report.Gain.Interior.good,hs.2.1.mass,ht.2.1.mass,hn.1 r a x]
  rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
