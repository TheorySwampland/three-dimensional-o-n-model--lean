module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Offer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform contrast, precision and prices on every recentered
window for the very same cutoff row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Residual (view atOffset view_after along unitScale unit_power unit_positive
  into_base time_limit)
open Meet.Trajectory (Position)

variable {w : ℕ → ℝ} {P Q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → Layers A}
    {v : Letters A} {n : ℕ} (h : Linked l w n K v κ D P Q)
    (i : Position l (size D P Q w n))

local notation "a" => size D P Q w n
local notation "z" => unitScale (size D P Q w n)
local notation "left" => view i.val P
local notation "right" => view i.val Q


include h in
omit [Nonempty A] in
theorem near (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ t : ℕ, ∀ᶠ s in slice l z B, Chain.Scale.Report.distance k t (left s) (right s) ≤ z s.1 := by
  obtain ⟨L,hL,hl⟩ := into_base h.positive i hB
  obtain ⟨t,ht⟩ := Residual.distances h hk
  refine ⟨t,?_⟩
  filter_upwards [hl,(time_limit l z B).eventually (ht L hL (1/64) (by norm_num))] with s hs ht
  exact ht _ hs

include h in
theorem high (j : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ t : ℕ, ∀ᶠ s in slice l z B,
      Update.Clip.Contrast (positive (h.target.floor s.1 (atOffset i.val s)) h.lower)
        (positive (h.source.floor s.1 (atOffset i.val s)) h.lower) t (z s.1^j) := by
  obtain ⟨L,hL,hl⟩ := into_base h.positive i hB
  obtain ⟨t,ht⟩ := Residual.contrast h hL ((j:ℝ)/64)
  refine ⟨t,?_⟩
  filter_upwards [hl,(time_limit l z B).eventually (ht.and h.positive.pos)] with s hs ht
  rw [unit_power ht.2]
  exact ht.1 _ hs

include h in
theorem low (S : ℕ → ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ t : ℕ, ∀ᶠ s in slice l z B,
      Reverse.Cost (right s) 2 t (z s.1^8)
        (correction h.lower (fun s => h.source.floor s.1 (atOffset i.val s)) left S s) := by
  obtain ⟨L,hL,hl⟩ := into_base h.positive i hB
  obtain ⟨t,ht⟩ := Residual.cost h hL
  refine ⟨t,?_⟩
  filter_upwards [hl,(time_limit l z B).eventually
    (ht.and (h.positive.pos.and (h.positive.zero.eventually_le_const one_pos)))]
    with s hs ht
  rw [unit_power ht.2.1]
  exact (ht.1 _ hs _).mono (Real.rpow_nonneg ht.2.1.le _) le_rfl le_rfl
    (Real.rpow_le_rpow_of_exponent_ge ht.2.1 ht.2.2 (by norm_num))

include h in
theorem precision (hN : D.sites ⊆ box N) (hs : ∀ s, N ≤ S s) (j : ℕ) :
    ∀ᶠ s in l,
    ‖Reverse.center D hN (hs s)
      (correction h.lower (fun s => h.source.floor s.1 (atOffset i.val s)) left S (s,0)) -
        (D.read (left (s,0)) - D.read (right (s,0)))‖ ≤ z s^j := by
  obtain ⟨L,hL,hl⟩ := i.size
  have h₀ := Residual.precision D hN h (show 0 < L+1 by positivity) ((j:ℝ)/64)
  filter_upwards [h₀,hl,h.positive.pos,h.positive.large] with s hs' hl hp hu
  rw [unit_power hp]
  have h₁ : ((atOffset i.val (s,0)).natAbs:ℝ) ≤ (L+1)*window a s := by
    rw [atOffset,add_zero]
    exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans hu))
  exact hs' _ h₁ _ (hs s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
