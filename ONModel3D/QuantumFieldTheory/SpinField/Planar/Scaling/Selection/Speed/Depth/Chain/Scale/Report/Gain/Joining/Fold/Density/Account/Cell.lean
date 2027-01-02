module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Select

/-! Choose a common rapid error for every recentered cell at every admissible radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

open WordJet (Direction)
open PowerSeries (coeff)
open Potential.Posterior (projection crop)
open Actual.Ancestor.Advance (weighted panel_read)

open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Meet (PositiveScale window)
open Scope (Window)
open Transition (Rate Small)

variable {a : ℕ → ℝ} {u₀ j : ℕ → ℕ}

open Backward (kernel)
open Estimate (Limit)
open Potential.Cell (value)
open Chain.Scale.Report.Gain.Carrier (Decays)
local notation "v₀" => value hκ hq Z₀

open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Recovery.Layer.Band.Tree (combine)

variable (he : Potential.Screen ν η)
    (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) (display hν).choose)

local notation "τ" => StatisticalMechanics.move
local notation "cut" => Chain.Scale.Report.Gain.Carrier.Balance.crop

include b h he ht ht' in
theorem cell (hW : Window l a R S) (d k r : ℕ) (hr : 2 ≤ r) (B : ℕ) (hB : 8 ≤ B) :
    ∃ E, Rapid l a E ∧ (∀ s, 0 < E s) ∧ ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i : ℕ, (i:ℝ) ≤ d*window a s → ∃ c : Direction, ∀ M : ℕ, window a s^2 ≤ M →
      ∀ v ∈ box M, ∀ hf : τ (width m • v) (box (combine M m)) ⊆ box (combine (B*M) m),
      ∀ hg : τ v (box M) ⊆ box (B*M),
      Potential.Posterior.Envelope (q s (R s+i+1)) k r (E s)
        (kernel hc (p s (R s+i)) (U s x (R s+i)) (B*M)
          (Potential.Cell.block hκ hq Z₀ s x (R s+i) m M ∘ cut hf) -
            (fun z => v₀ s x (R s+i+1) M (cut hg z) + c)) := by
  refine Scope.select hW.live (fun s E => ∀ x, ‖x‖ ≤ 1 →
      ∀ i : ℕ, (i:ℝ) ≤ d*window a s → ∃ c : Direction, ∀ M : ℕ, window a s^2 ≤ M →
      ∀ v ∈ box M, ∀ hf : τ (width m • v) (box (combine M m)) ⊆ box (combine (B*M) m),
      ∀ hg : τ v (box M) ⊆ box (B*M),
      Potential.Posterior.Envelope (q s (R s+i+1)) k r E
        (kernel hc (p s (R s+i)) (U s x (R s+i)) (B*M)
          (Potential.Cell.block hκ hq Z₀ s x (R s+i) m M ∘ cut hf) -
            (fun z => v₀ s x (R s+i+1) M (cut hg z) + c))) ?_
  intro c _
  filter_upwards [Density.Shift.uniform b h he ht hν ht' hW.live.window_top hW.time
    (d:ℝ) c k r hr B hB] with s h x hx i hi
  exact h x hx (R s+i) (by simpa only [Nat.cast_add,add_sub_cancel_left,Int.natAbs_natCast] using hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
