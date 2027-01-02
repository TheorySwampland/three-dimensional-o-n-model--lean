module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Normalize a difference by its known size, preserving all unquotiented equations on the squared scale. -/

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
open Actual.Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)

def Local (l : Filter ℕ) (y : ℕ → ℝ) (q : Time → Letters A) (n : ℕ)
    (U : Time → Layers A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ s in slice l y B,
    Decays (q s) k d (y s.1^n) (U s)

def Modulo (l : Filter ℕ) (y : ℕ → ℝ) (hh : ∀ i, Homogeneous (q i)) (n : ℕ)
    (U : Time → Layers A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ,
    ∀ᶠ s in slice l y B, Rep (hh s) k d (y s.1^n) b (y s.1^(-(u:ℝ)))
      (summed (q s) (U s))

def Forward (K : Channel (width m) A) (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ)
    (hq : ∀ s, Lower (q s) κ) (hh : ∀ i, Homogeneous (q i)) (n : ℕ)
    (U : Time → Layers A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ s in slice l y B,
    ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) k d (y s.1^(n+4)) (fieldError hh hκ hq U s ht)

def Normal (β : Group3 →* Equiv.Perm A) (hκ : 0 < κ)
    (l : Filter ℕ) (y : ℕ → ℝ) (hq : ∀ s, Lower (q s) κ) (U : Time → Layers A) : Prop :=
  ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, Invariant β (U s) ∧
    Centered (summed (q s) (U s)) ∧
    Jet.canonical (positive (hq s) hκ) (summed (q s) (U s)) = U s

omit [Nonempty A] in
theorem scaled_price (hy : PositiveScale l y) (hu : Local l y q n U)
    (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l (square y) B, Decays (q s) k d 1 (scaled y n U s) := by
  obtain ⟨d,hd,h⟩ := hu k hk (2*B) (by positivity)
  refine ⟨d,hd,?_⟩
  filter_upwards [h.filter_mono (outside hy hB),(time_limit _ _ _).eventually hy.pos] with s hs hp
  have ht := hs.scale (y s.1^n)⁻¹
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp n)),inv_mul_cancel₀ (pow_pos hp n).ne'] at ht
  exact ht

omit [Nonempty A] in
theorem scaled_shift (hy : PositiveScale l y) (hu : Modulo l y hh j U) (hj : n+6 ≤ j)
    (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in slice l (square y) B,
      Rep (hh s) chargeOrder d (square y s.1^3) b (square y s.1^(-(u:ℝ)))
        (summed (q s) (scaled y n U s)) := by
  obtain ⟨d,hd,b,hb,u,h⟩ := hu chargeOrder order_two (2*B) (by positivity)
  refine ⟨d,hd,b,hb,n+u,?_⟩
  have hz := time_limit l (square y) B
  filter_upwards [h.filter_mono (outside hy hB),hz.eventually hy.pos,
    hz.eventually (hy.zero.eventually_le_const one_pos)] with s hs hp hl
  rw [scaled,summed_scale]
  refine (hs.scale _).mono le_rfl le_rfl ?_ le_rfl ?_
  · rw [square,abs_of_pos (inv_pos.mpr (pow_pos hp _)),inv_mul_le_iff₀ (pow_pos hp _),
      ← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one hp.le hl hj
  rw [Residual.cancel hp,square]
  exact Real.rpow_le_rpow_of_nonpos (pow_pos hp _) (pow_le_of_le_one hp.le hl (by decide : 2 ≠ 0))
    (neg_nonpos.mpr (Nat.cast_nonneg _))

theorem scaled_forward (hy : PositiveScale l y)
    (hu : Forward K hκ l y hq hh n U) (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l (square y) B, ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) k d (square y s.1^2) (fieldError hh hκ hq (scaled y n U) s ht) := by
  obtain ⟨d,hd,h⟩ := hu k hk (2*B) (by positivity)
  refine ⟨d,hd,?_⟩
  filter_upwards [h.filter_mono (outside hy hB),(time_limit _ _ _).eventually hy.pos]
    with s hs hp ht
  rw [Stream.scaled_field]
  refine ((hs ht).scale _).mono le_rfl le_rfl ?_
  rw [square,abs_of_pos (inv_pos.mpr (pow_pos hp _)),pow_add,
    inv_mul_cancel_left₀ (pow_pos hp n).ne',← pow_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
