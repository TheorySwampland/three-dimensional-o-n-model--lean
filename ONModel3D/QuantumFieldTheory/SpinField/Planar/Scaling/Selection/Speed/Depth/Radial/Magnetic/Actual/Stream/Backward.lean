module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Choice
import Mathlib.Tactic.Positivity

/-! Clipped reverse defect on every fixed interval, with the last
unpaired insertion paid by the same contrast estimate. -/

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

open Update.Clip (order length last)
open Chain.Scale.Report.Gain.Carrier.Balance (PosteriorExpansion)
open Residual (scale_slice next_slice subinterval)

def reverseMoment (j : ℕ) := 2*order (length j) 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem backward (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (hr : Update.Ring.Physical ν η) (he : PosteriorExpansion ν ε)
    (hδ : δ ≤ min η ε) (j : ℕ) (hB : 0 < B) :
    ∃ I : ℕ, ∀ {J : ℕ}, I ≤ J → ∀ {d b : ℝ} {u n : ℕ} {U H : Time → Layers A},
    0 < d → 0 < b →
    (∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) →
    ∃ a : ℕ, ∃ C > (0:ℝ), ∀ᶠ s in slice l y B,
      Cost (q s) (reverseMoment j) a (C*y s.1^j)
        (rowError hc hκ hq (S := S) (H+U) (correction hκ hq p S) s -
          (terms hc hκ hq S j s (pair (S := S) (H+U) (correction hκ hq p S) s)).2) := by
  obtain ⟨I,L,hI,hL,h₀⟩ := Update.Clip.physical hr he hc hκ j
  let o := order (length j) 2
  refine ⟨I+o,?_⟩
  intro J hJ d b u n U H hd hb hU
  obtain ⟨d',hd',C,hC,hg⟩ := h.edges I hI B hB
  obtain ⟨a,ha⟩ := h.near (2*L) (by omega) B hB
  obtain ⟨w,hw⟩ := h.high (2*j+1) (B+1) (by positivity)
  obtain ⟨τ,hτ,ξ,hξ,c,T₀,hT,h₀⟩ := h₀ d' hd' C hC d hd b hb u a w
  obtain ⟨T₁,hT',h₁⟩ := last hr m (orders j) 2 w two_pos hd (show 0 < (6:ℝ) by norm_num)
  rw [length_eq] at h₁
  let a' := max c (w+3*length j)
  refine ⟨a',T₀+T₁,add_pos hT hT',?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [hg,ha,h.valid B hB,hU,h.step (hδ.trans (min_le_left _ _)) B hB,
    hw.filter_mono (subinterval h.positive (le_add_of_nonneg_right zero_le_one)),
    (next_slice h.positive B).eventually hw,hy.pos,hy.zero.eventually_le_const hξ,
    hy.zero.eventually_le_const one_pos,(time_limit l y B).eventually (h.panel τ hτ)]
    with s hg ha hv hu hstep hw hw' hp' hs' hy' hs
  obtain ⟨f,f',g,g',hf,hg,hv₀,_⟩ := hg
  obtain ⟨L,P,O,hP,hO,hpo,_⟩ := hv
  have hZ := hu.combined
  rw [hv₀] at hZ
  have ht := h₀ (hp s) (hp (after s)) (hq s) (hq (after s)) hf.base.homogeneous (hh s)
    hf.push hg.push hf.averaged hg.averaged P O hδ hP hO hpo hp' hs' hs ha
    (hu.total.mono (show max (2*I) o ≤ 2*J by omega) le_rfl le_rfl)
    (hZ.mono (by omega) le_rfl le_rfl) hw hw'
  have ht' := h₁ hc (positive (hq s) hκ) (positive (hq (after s)) hκ)
    hp' hstep.1 (hu.total.mono (show o ≤ 2*J by omega) le_rfl le_rfl)
    (hw'.price (S s.1))
  rw [gap_eq hc hκ hq (S := S) _ _ s hg.push,add_mul]
  have ho : o ≤ reverseMoment j := Nat.le_mul_of_pos_left _ two_pos
  have hj : j ≤ length j := by unfold length; omega
  exact (ht.mono (mul_pos hT (pow_pos hp' _)).le le_rfl (le_max_left _ _) le_rfl).add
    (ht'.mono (mul_pos hT' (pow_pos hp' _)).le ho (le_max_right _ _)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp'.le hy' hj) hT'.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
