module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Improve

/-! Recover one full power of smallness for the original centered field when the charge is invisible at a higher precision. -/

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

open Critical NonGaussian
open Selection.Letter.Packet.Field (Model)
open Actual.Inset (RouteTo)
open Actual.Physical (Centered)
open Actual.Stream (fieldError)

variable {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem bound [l.NeBot] [CompleteSpace X]
    (hν : IsFreeBoundaryState betaChi ν) (hε : ε ≤ cutoff hν)
    (W : Physical.System ν w g Z D ε L)
    (route : RouteTo ν w.interior κ ε (level hν) g Z l y q S)
    (h : Setting ν δ w.interior w.U.letter l y q S)
    (hr : Stable ν δ) (hp : Update.Ring.Physical ν δ)
    (hl : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m)
    (hs : ∀ s, W.N ≤ S s)
    (hv : ∀ M : ℕ, 2 ≤ M → ∀ B > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ s in slice l y B,
      Decays (q s) M d 1 (V s))
    (ht : ∀ B > (0:ℝ), ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in slice l y B,
      Rep (hh s) chargeOrder e (y s.1^3) b (y s.1^(-(u:ℝ))) (summed (q s) (V s)))
    (hi : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B,
      Invariant w.U.letter (V s) ∧ Centered (summed (q s) (V s)))
    (hf : ∀ M : ℕ, 2 ≤ M → ∀ B > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in slice l y B,
      ∀ ht : w.K.push (q s) = q (after s),
      Source.Bound (q (after s)) M c (y s.1^2) (fieldError hh hκ hq V s ht)) (k : ℕ)
    (hB : 0 < B) :
    ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, Source.Bound (q s) k d (y s.1) (summed (q s) (V s)) := by
  let i := max k chargeOrder
  have hi' : 2 ≤ i := order_two.trans (le_max_right ..)
  have hx : ∀ᶠ s in l, ‖Reverse.center D W.sites (hs s) (0 : Reverse.Row A (S s))‖ ≤ y s^2 :=
    .of_forall fun _ => by rw [map_zero,norm_zero]; exact sq_nonneg _
  have hw : ∀ M ≥ 2*i, ∀ B > (0:ℝ),
      Window w.U.letter w.interior hκ l y hq hh S V (fun _ => 0) i M B := by
    intro M hM B hB
    exact observed h hr hp hB (le_max_right ..) hM (hv _ (by omega) B hB)
      (ht B hB) (hi B hB) (hf _ (by omega) B hB)
  obtain ⟨_,d,hd,hb⟩ := improve hν hε W route hl ho hm h.respects hs h.positive
    (G := fun _ => 0) hx hi' hB hw
  exact ⟨d,hd,hb.mono fun _ hs => hs.2.mono (le_max_left ..) le_rfl le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
