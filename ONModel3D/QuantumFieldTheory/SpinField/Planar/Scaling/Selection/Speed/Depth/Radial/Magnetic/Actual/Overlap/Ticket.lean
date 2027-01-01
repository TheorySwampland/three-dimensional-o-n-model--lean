module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
import Mathlib.Tactic.Positivity

/-! Convert the two scaled residuals into the same interior
estimate used for comparison with a physical curve. -/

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

theorem submit (h : Setting ν δ hc β l y q S)
    (hr : Residual.Rough ν η) (hδ : δ ≤ η)
    (hk : 2 ≤ k) (hM : 2*k ≤ M) (hJ : 2*M ≤ J)
    (hB : 0 < B) (hd : 0 < d) (hb : 0 < b) (he : 0 < e)
    (hU : ∀ᶠ s in slice l y (B+1), Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s))
    (hG : ∀ᶠ s in slice l y B, Cost (q s) k a (y s.1^n) (G s))
    (hrow : ∀ᶠ s in slice l y B, Cost (q s) k t (y s.1^2)
      (rowError hc hκ hq (S := S) (scaled y n U) (dual y n S G) s))
    (hf : ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Chain.Scale.Report.Gain.Carrier.Balance.ApproxShifts (hh (after s))
        (positive (hq (after s)) hκ) (2*M) e (y s.1^(-(v:ℝ))) (y s.1^2)
        (fieldError hh hκ hq (scaled y n U) s ht)) :
    Ready β hc hκ l y hq hh S V H G k M n B := by
  obtain ⟨d',hd',e',he',hr⟩ := Residual.step hr (scale_slice h.positive B) m k M
    (by omega) hM hd he v
  let a' := max 4 (max a t)
  refine ⟨scaled y n U,a',le_max_left _ _,d,hd,b,hb,d',hd',e',he',u,v+1,?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [hr,h.step hδ B hB,hG,hrow,hf,hy.pos,hy.zero.eventually_le_const one_pos,
    hU.filter_mono (subinterval h.positive (le_add_of_nonneg_right zero_le_one)),
    (next_slice h.positive B).eventually hU] with s hr ht hg hw hf hp' hu h₀ h₁
  have h₀' := h₀.scaled hp'
  have h₁' := h₁.scaled hp'
  have hi := Jet.symmetric_scale h₀.symmetric (y s.1^n)⁻¹
  have hi' := Jet.symmetric_scale h₁.symmetric (y s.1^n)⁻¹
  refine ⟨h₀'.mono (by omega) le_rfl le_rfl,?_,
    Residual.start (by omega) hd (h₀'.mono (by omega) le_rfl le_rfl) hi,
    hr hc (positive (hq s) hκ) (positive (hq (after s)) hκ) ht.1 (hh (after s))
      h.respects ht.2.1 ht.2.2 (h₀'.mono (by omega) le_rfl le_rfl)
      (h₁'.mono (by omega) le_rfl le_rfl) hi hi' (hf ht.1.push),
    (scaled_cost (G := G) hg hp').mono zero_le_one le_rfl
      ((le_max_left _ _).trans (le_max_right _ _)) (one_le_inv₀ hp' |>.mpr hu),
    hw.mono (sq_nonneg _) le_rfl ((le_max_right _ _).trans (le_max_right _ _))
      (Residual.two_le hp' hu)⟩
  rw [scaled,Chain.Scale.Report.Gain.Carrier.summed_scale,smul_inv_smul₀ (pow_pos hp' n).ne']
  exact h₀.shifts.mono (by omega) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
