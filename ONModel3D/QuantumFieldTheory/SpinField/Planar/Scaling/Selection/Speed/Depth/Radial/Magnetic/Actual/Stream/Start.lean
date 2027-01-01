module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Match
import Mathlib.Tactic.Positivity

/-! Start the improvement from four powers of the working scale on
every fixed interval. -/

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

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

theorem start (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (g : Guess hc β hκ l y p hq hh D hN hs H F T j) :
    ∃ k : ℕ, Match l y hh S V H (correction hκ hq p S) F 4 k := by
  obtain ⟨k,hk,hg⟩ := g.small
  refine ⟨k,hk,fun B hB => ?_⟩
  have hy := scale_slice h.positive B
  have he : ∀ᶠ s in slice l y B, y s.1^8+y s.1^7 ≤ y s.1^4 := by
    filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,
      absorb_nat hy (by decide : 4 < 7) 2] with s hp hu ht
    rw [two_mul] at ht
    exact (add_le_add (pow_le_pow_of_le_one hp.le hu (by decide : 7 ≤ 8)) le_rfl).trans ht
  constructor
  · obtain ⟨a,ha⟩ := h.low B hB
    obtain ⟨b,hb⟩ := small_row h.positive hg hB
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb,he,hy.pos] with s ha hb he hp
    exact (subtract (ha.mono (by positivity) hk (le_max_left _ _) le_rfl)
      (hb.mono (by positivity) le_rfl (le_max_right _ _) le_rfl)).mono
      (by positivity) le_rfl le_rfl he
  intro J hJ
  obtain ⟨c,hc',b,hb,u,hv⟩ := h.initial J hJ B hB
  obtain ⟨d,hd,hd'⟩ := (hg B hB).field (2*J) (by omega)
  have hmin := lt_min hc' hd
  refine ⟨min c d,hmin,b,hb,u,?_⟩
  filter_upwards [hv,hd',he] with s hv hd' he
  have h₀ := hv.mono le_rfl (min_le_left _ d) le_rfl le_rfl le_rfl
  have h₁ := h₀.sub (by omega) hmin (hd'.mono le_rfl (min_le_right _ _) le_rfl)
  exact h₁.mono le_rfl le_rfl he le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
