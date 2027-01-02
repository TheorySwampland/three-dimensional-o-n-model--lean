module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Result
import Mathlib.Tactic.Positivity

/-! Fit the two actual update errors into the interior comparison at a single chosen representative. The required dual order precedes the choice of the moment budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney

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

open Actual.Stream (Data Match Ready)
open Actual.Overlap (Setting Trial Uniform)
variable {hhp : ∀ i, Homogeneous (p i)} {P : Time → Layers A}
    {G Gp : ∀ s : Time, Reverse.Row A (S s.1)}
    {Tp : ∀ s : Time, Update.Power.Pair A (S s.1)}

open Actual.Stream (Choice index demand full pair terms)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts display)
open Update.Clip (order length)
open Residual (subinterval)
open NonGaussian

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (f : Trial hc β hκ l y hq hh S H F T j)
    (g : Trial hc β hκ l y hp hhp S P Gp Tp j)

local notation "G₀" => Dual.moved hκ hq p S Gp

include h f g in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (u₀ : Setting ν δ hc β l y q S) (v : Setting ν δ hc β l y p S)
    (hr : Overlap.Uniform ν δ)
    (e : Match l y hh S (V+layer p q P) H G₀ F n k)
    (hn : 4 ≤ n) (hj : 2*n+12 ≤ j) :
    ∃ i₀ ≥ 2, ∀ i ≥ i₀, ∀ M ≥ 2*i, ∀ B > (0:ℝ),
      Ready β hc hκ l y hq hh S (V+layer p q P) H (G₀-F) i M n B := by
  obtain ⟨η,_,_,τ,hη,_,_,hτ,hph,_,_,ht⟩ := hr.resource
  obtain ⟨k₁,hk₁,h₁⟩ := f.small
  obtain ⟨k₂,_,h₂⟩ := f.high
  obtain ⟨k₃,hk₃,hp₀,hq₀⟩ := Backward.row_bound h g
  let price := 2*order (length j) k₃
  let i₀ := max k (max price (index j k k₁ k₂))
  have hi₀ : 2 ≤ i₀ := e.1.trans (le_max_left _ _)
  refine ⟨i₀,hi₀,?_⟩
  intro i hi M hM B hB
  have hi' := hi₀.trans hi
  have hM' : 2 ≤ M := by omega
  have hB' : 0 < B+1 := by positivity
  have hsub := subinterval h.positive (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  obtain ⟨I₁,hf'⟩ := Forward.forward h g hν hδ v hr hB hM' hj
  obtain ⟨I₂,hb'⟩ := Backward.backward h g hν hδ v u₀ hr hk₃ hp₀ hq₀ hB hj
  let J := I₁+I₂+demand j M (max k₁ k)+2*M
  have hJ : 2*M ≤ J := by unfold J; omega
  obtain ⟨d,hd,b,hb,u,U,hU⟩ := Whitney.choose h f g e hn J (by omega) hB'
  have hu := hU.filter_mono hsub
  obtain ⟨e₁,he₁,hA⟩ := representative h g (by omega) hn hd hB' hU
  obtain ⟨e₀,he₀,w,he⟩ := hf' (by unfold J; omega : I₁ ≤ J) he₁ hb hA
  rw [raw_sum] at he
  obtain ⟨a,ha⟩ := hb' (by unfold J; omega : I₂ ≤ J) he₁ hd hb
    (Forward.chosen (hA.filter_mono hsub)) (raw_sum p q P H U) (hu.mono fun _ hi => hi.total)
  obtain ⟨c,hc',a',hv⟩ := Overlap.adjust_terms (j := j) u₀ hph hη e hn hB hk₁
    (by omega : 1 ≤ M) (by unfold J; omega) (h₁ B hB) hd hu
  obtain ⟨c',hc'',a'',hz⟩ := Overlap.merge h.positive (by omega : 1 ≤ M) (by omega : n+3 ≤ j-1)
    (h₂ B hB) hv hc'
  have hfield := Overlap.adjust u₀ f (by omega : n+3 ≤ j) hM' (by omega)
    hB hd hc'' hU hz (e := e₀) (v := w) (by
      filter_upwards [he] with s hs ht
      rw [full,Forward.terms_stage]
      exact hs ht)
  have hrow := Overlap.subtract_row u₀ f hB (hz.mono fun _ h => h.row) ha
  obtain ⟨b',hg⟩ := (e.2 B hB).1
  refine Overlap.submit u₀ ht hτ hi' hM hJ hB hd hb he₀ hU (a := b')
    ?_ (t := max a a'') ?_ hfield
  · filter_upwards [hg,(scale_slice h.positive B).pos] with s hg hy
    exact hg.mono (pow_pos hy n).le ((le_max_left _ _).trans hi) le_rfl le_rfl
  filter_upwards [hrow] with s hs
  exact hs.mono (sq_nonneg _) ((le_max_right _ _).trans hi) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
