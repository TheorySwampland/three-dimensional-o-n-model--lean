module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Prepare
import Mathlib.Tactic.Positivity

/-! Two trials on a common law and panel. Matching at order four
follows directly from their individual smallness. -/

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

structure Setting (ν : ProbabilityMeasure Ω) (δ : ℝ) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (l : Filter ℕ) (y : ℕ → ℝ)
    (q : Time → Letters A) (S : ℕ → ℕ) : Prop where
  positive : PositiveScale l y
  respects : Respects β K
  step : ∀ {η : ℝ}, δ ≤ η → ∀ B > (0:ℝ), ∀ᶠ s in slice l y B,
    Update.Ring.Step ν hc (q s) (q (after s)) η ∧ Symmetric β (q s) ∧ Symmetric β (q (after s))
  panel : ∀ τ > (0:ℝ), ∀ᶠ s in l, y s^(-τ) ≤ (S s:ℝ)

theorem begin_match (hy' : PositiveScale l y) (z : Trial hc β hκ l y hq hh S V G Z j)
    (g : Trial hc β hκ l y hq hh S H F T j) :
    ∃ k : ℕ, Match l y hh S V H G F 4 k := by
  obtain ⟨k,hk,hg⟩ := g.small
  obtain ⟨k',_,hz⟩ := z.small
  refine ⟨max k' k,hk.trans (le_max_right ..),fun B hB => ?_⟩
  have hy := scale_slice hy' B
  have he : ∀ᶠ s in slice l y B, y s.1^7+y s.1^7 ≤ y s.1^4 := by
    simpa only [two_mul] using absorb_nat hy (by decide : 4 < 7) 2
  constructor
  · obtain ⟨a,ha⟩ := small_row hy' hz hB
    obtain ⟨b,hb⟩ := small_row hy' hg hB
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb,he,hy.pos] with s ha hb he hp
    exact (subtract (ha.mono (by positivity) (le_max_left _ _) (le_max_left _ _) le_rfl)
      (hb.mono (by positivity) (le_max_right _ _) (le_max_right _ _) le_rfl)).mono
      (by positivity) le_rfl le_rfl he
  intro J hJ
  obtain ⟨c,hc',hv⟩ := (hz B hB).field (2*J) (by omega)
  obtain ⟨d,hd,hd'⟩ := (hg B hB).field (2*J) (by omega)
  have hmin := lt_min hc' hd
  refine ⟨min c d,hmin,1,one_pos,0,?_⟩
  filter_upwards [hv,hd',he] with s hv hd' he
  have h₀ : Rep (hh s) J (min c d) (y s.1^7) 1 (y s.1^(-((0:ℕ):ℝ))) (summed (q s) (V s)) := by
    refine ⟨V s,hv.mono le_rfl (min_le_left ..) le_rfl,?_⟩
    have hx := Chain.Scale.Report.Gain.Carrier.Tier.constant_shifts
      (d := 1) (hh s) (by omega : 1 ≤ 2*J) 0
    rw [zero_smul] at hx
    rw [sub_self,Nat.cast_zero,neg_zero,Real.rpow_zero]
    exact hx.mono le_rfl le_rfl zero_le_one
  have h₁ := h₀.sub (by omega) hmin (hd'.mono le_rfl (min_le_right _ _) le_rfl)
  exact h₁.mono le_rfl le_rfl he le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
