module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Subtract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Ticket
import Mathlib.Tactic.Positivity

/-! Prepare one gain in the common interior comparison. The dual
moment threshold is fixed before the field moment and interval. -/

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
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts NormLE)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
variable {i : ℕ}

open Update.Clip (order length)

structure Uniform (ν : ProbabilityMeasure Ω) (δ : ℝ) : Prop where
  resource : Resource ν δ
  stable : Stable ν δ
  screen : Potential.Screen ν δ
  gauge : Potential.Gauge ν δ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem prepare (h : Setting ν δ hc β l y q S) (r₀ : Uniform ν δ)
    (z : Trial hc β hκ l y hq hh S V G Z j) (g : Trial hc β hκ l y hq hh S H F T j)
    (e : Match l y hh S V H G F n k)
    (hn : 4 ≤ n) (hj : n+5 ≤ j) :
    ∃ i₀ ≥ 2, ∀ i ≥ i₀, ∀ M ≥ 2*i, ∀ B > (0:ℝ),
      Ready β hc hκ l y hq hh S V H (G-F) i M n B := by
  obtain ⟨η,_,_,τ,hη,_,_,hτ,hr,_,_,ht⟩ := r₀.resource
  obtain ⟨k₁,hk₁,h₁⟩ := g.small
  obtain ⟨k₂,_,h₂⟩ := g.high
  obtain ⟨k₃,hk₃,h₃⟩ := z.small
  obtain ⟨k₄,_,h₄⟩ := z.high
  let price := max (order (length j) k₃) k₄
  let i₀ := max k (max price (index j k k₁ k₂))
  have hk := e.1
  have hi₀ : 2 ≤ i₀ := hk.trans (le_max_left _ _)
  refine ⟨i₀,hi₀,?_⟩
  intro i hi M hM B hB
  have hi' := hi₀.trans hi
  have hM' : 2 ≤ M := by omega
  have hB' : 0 < B+1 := by positivity
  have hsub := subinterval h.positive (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  obtain ⟨I₁,hf'⟩ := Overlap.forward h r₀.stable r₀.screen r₀.gauge z hM' hB
  let J := I₁+price+demand j M (max k₁ k)+2*M
  have hJ : 2*M ≤ J := by unfold J; omega
  obtain ⟨d,hd,b,hb,u,U,hU⟩ := Overlap.choose h z g e hn J (by omega) hB'
  have hu := hU.filter_mono hsub
  obtain ⟨e₀,he₀,v,he⟩ := hf' (by unfold J; omega : I₁ ≤ J) hj hd hb hU
  obtain ⟨a,ha⟩ := Overlap.backward h r₀.stable z hB hk₃ (h₃ B hB) (h₄ B hB)
    (by unfold J price; omega) hj hd hb hu
  obtain ⟨c,hc',a',hv⟩ := adjust_terms (j := j) h hr hη e hn hB hk₁ (by omega : 1 ≤ M)
    (by unfold J; omega) (h₁ B hB) hd hu
  obtain ⟨c',hc'',a'',hz⟩ := Overlap.merge h.positive (by omega : 1 ≤ M) (by omega : n+3 ≤ j-1)
    (h₂ B hB) hv hc'
  have hfield := Overlap.adjust h g (by omega : n+3 ≤ j) hM' (by omega) hB hd hc'' hU hz he
  have hrow := Overlap.subtract_row h g hB (hz.mono fun _ h => h.row) ha
  obtain ⟨b',hg⟩ := (e.2 B hB).1
  refine submit h ht hτ hi' hM hJ hB hd hb he₀ hU (a := b')
    ?_ (t := max a a'') ?_ hfield
  · filter_upwards [hg,(scale_slice h.positive B).pos] with s hg hy
    exact hg.mono (pow_pos hy n).le ((le_max_left _ _).trans hi) le_rfl le_rfl
  filter_upwards [hrow] with s hs
  exact hs.mono (sq_nonneg _) ((le_max_right _ _).trans hi) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
