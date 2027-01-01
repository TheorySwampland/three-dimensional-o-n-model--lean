module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Resource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Ticketed
import Mathlib.Tactic.Positivity

/-! A single threshold on the dual moment suffices at every
larger field moment and on every larger input interval. -/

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

open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Step Start)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem prepare (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (r₀ : Resource ν δ)
    (g : Guess hc β hκ l y p hq hh D hN hs H F T j)
    (e : Match l y hh S V H (correction hκ hq p S) F n k)
    (hn : 4 ≤ n) (hj : n+3 ≤ j) :
    ∃ i₀ ≥ 2, ∀ i ≥ i₀, ∀ M ≥ 2*i, ∀ B > (0:ℝ),
      Ready β hc hκ l y hq hh S V H (correction hκ hq p S - F) i M n B := by
  obtain ⟨η,ε,ξ,τ,hη,hε,hξ,hτ,hr,hp',hf,ht⟩ := r₀
  obtain ⟨k₁,hk₁,h₁⟩ := g.small
  obtain ⟨k₂,_,h₂⟩ := g.high
  let i₀ := max k (index j k k₁ k₂)
  have hk := e.1
  have hi₀ : 2 ≤ i₀ := hk.trans (le_max_left _ _)
  refine ⟨i₀,hi₀,?_⟩
  intro i hi M hM B hB
  have hi' := hi₀.trans hi
  have hM' : 2 ≤ M := by omega
  have hB' : 0 < B+1 := by positivity
  have hsub := subinterval h.positive (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  obtain ⟨I₁,hf'⟩ := forward h (le_min hη hξ)
    (Update.Forward.physical hr hf hc r h.kernel β h.respects hκ h.small j M
      (by omega) (by omega)) hB
  obtain ⟨I₂,hr'⟩ := backward h hr hp' (le_min hη hε) j hB
  let J := I₁+I₂+demand j M (max k₁ k)+2*M
  have hJ : 2*M ≤ J := by unfold J; omega
  obtain ⟨d,hd,b,hb,u,U,hU⟩ := select h g e hn J (by omega) hB'
  have hu := hU.filter_mono hsub
  obtain ⟨e₀,he₀,v,he⟩ := hf' (by unfold J; omega : I₁ ≤ J) hd hb hU
  obtain ⟨a,C,hC,ha⟩ := hr' (by unfold J; omega : I₂ ≤ J) hd hb hu
  obtain ⟨c,hc',a',hv⟩ := vary (j := j) h hr hη e hn hB hk₁ (by omega : 1 ≤ M)
    (by unfold J; omega) (h₁ B hB) hd hu
  obtain ⟨c',hc'',a'',hz⟩ := merge h.positive (by omega : 1 ≤ M) hj (h₂ B hB) hv hc'
  have hfield := adjust h g hj hM' (by omega) hB hd hc'' hU hz he
  have hrow := subtract_row h g hj (le_max_left _ _) hB (hz.mono fun _ h => h.row) hC ha
  obtain ⟨b',hg⟩ := (e.2 B hB).1
  refine ticket h ht hτ hi' hM hJ hB hd hb he₀ hU (a := b')
    ?_ (t := max a a'') ?_ hfield
  · filter_upwards [hg,(scale_slice h.positive B).pos] with s hg hy
    exact hg.mono (pow_pos hy n).le ((le_max_left _ _).trans hi) le_rfl le_rfl
  filter_upwards [hrow] with s hs
  exact hs.mono (sq_nonneg _) ((le_max_right _ _).trans hi) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
