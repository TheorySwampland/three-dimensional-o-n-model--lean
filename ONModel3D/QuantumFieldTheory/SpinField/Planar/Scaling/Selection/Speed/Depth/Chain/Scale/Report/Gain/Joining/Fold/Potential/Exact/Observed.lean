module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Window
import Mathlib.Tactic.Positivity

/-! Use a zero dual row when the true first-order posterior charge is already negligible in every required shift class. -/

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
open Actual.Stream (fieldError rowError)

omit [Nonempty A] in
theorem zero_cost {p : Letters A} {n a : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    Cost p k a D (0 : Reverse.Row A n) := by
  refine ⟨rfl,fun i hi f => ?_⟩
  rw [LinearMap.zero_apply,abs_zero]
  exact mul_nonneg (mul_nonneg hD (by positivity)) (Reverse.normAt_nonneg _ _ _)

omit [Nonempty A] in
theorem zero_error {i : Time} (hp : 0 < y i.1) (hu : y i.1 ≤ 1)
    (h : Cost (q i) chargeOrder 4 (y i.1^2)
      (charge hc hκ (hq i) (S i.1) (V i))) (hk : chargeOrder ≤ k) :
    Cost (q i) k 4 (y i.1^((3:ℝ)/2)) (rowError hc hκ hq (S := S) V (fun _ => 0) i) := by
  have hz : rowError hc hκ hq (S := S) V (fun _ => 0) i =
      -charge hc hκ (hq i) (S i.1) (V i) := by
    apply LinearMap.ext
    intro f
    change ((0:ℝ)-0) - charge hc hκ (hq i) (S i.1) (V i) f =
      -charge hc hκ (hq i) (S i.1) (V i) f
    rw [sub_zero,zero_sub]
  rw [hz,← neg_one_smul ℝ]
  have hv := scale_cost h (-1)
  rw [abs_neg,abs_one,one_mul] at hv
  exact hv.mono (sq_nonneg _) hk le_rfl (Residual.two_le hp hu)

theorem observed (h : Setting ν δ hc β l y q S) (hr : Stable ν δ)
    (hp : Update.Ring.Physical ν δ) (hB : 0 < B) (hk : chargeOrder ≤ k) (hM : 2*k ≤ M)
    (hv : ∃ d > (0:ℝ), ∀ᶠ s in slice l y B, Decays (q s) (2*M) d 1 (V s))
    (ht : ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in slice l y B,
      Rep (hh s) chargeOrder e (y s.1^3) b (y s.1^(-(u:ℝ))) (summed (q s) (V s)))
    (hi : ∀ᶠ s in slice l y B, Invariant β (V s) ∧ Centered (summed (q s) (V s)))
    (hf : ∃ c > (0:ℝ), ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) M c (y s.1^2) (fieldError hh hκ hq V s ht)) :
    Window β hc hκ l y hq hh S V (fun _ => 0) k M B := by
  obtain ⟨d,hd,hv⟩ := hv
  obtain ⟨c,hc',hf⟩ := hf
  obtain ⟨e,he,b,hb,u,ht⟩ := ht
  have hv' := hv.mono fun _ h => h.mono (by omega : chargeOrder ≤ 2*M) le_rfl le_rfl
  have hc := charge_small (hκ := hκ) (hq := hq) h hr hp hB hd he hb hv' ht
  have hy := scale_slice h.positive B
  refine ⟨4,le_rfl,d,hd,c,hc',?_⟩
  filter_upwards [hv,hf,hi,hc,h.step le_rfl B hB,hy.pos,hy.zero.eventually_le_const one_pos]
    with s hv hf hi hc hs hp hu
  exact ⟨hs.2.1,hi.1,hi.2,hv,hf,zero_cost (by positivity),zero_error hp hu hc hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
