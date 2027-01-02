module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Combine
import Mathlib.Tactic.Positivity

/-! Recover the forward residual of the neighboring trial, using the same representative on the original and extended time windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward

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
open NonGaussian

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

open Chain.Scale.Report.Gain.Carrier.Balance (PosteriorExpansion display Moment)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Update.Clip (order reach)
open Critical.Cut (box_subset)
open Scope (Panel)
open Meet.Taylor (table)

variable {I : Type} {t : Filter I} {σ : I → Time} {s R : I → ℕ}
    {e b : ℝ} {d L J M u : ℕ} {A₀ U : Time → Layers A}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)

open Chain.Scale.Report.Gain.Carrier.Balance (NormLE)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Update.Ring (Step)
open Residual (next_slice)

open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts)
open Actual.Update.Ring (Physical)
open Actual.Stream (orders terms pair fieldError Choice)
open Actual.Overlap (stage)
open Update.Clip (length)
variable (g : Trial hc β hκ l y hp hhp S P Gp Tp j)

omit [Nonempty A] in
theorem chosen
    (hA : ∀ᶠ i in slice l y B, Choice β (hh i) J 3 e b u (y i.1) (V i) 0 (A₀ i)) :
    Change.base l y B hh V A₀ J e b u := by
  filter_upwards [hA] with i hi
  exact ⟨hi.field,by simpa only [zero_add] using hi.combined⟩

omit [Nonempty A] in
theorem next (hy : PositiveScale l y)
    (hA : Light (slice l y (B+1)) p 2 P) :
    Light (slice l y B) (p ∘ after) 2 (P ∘ after) := by
  obtain ⟨d,hd,C,hC,ht⟩ := hA
  exact ⟨d,hd,C,hC,(next_slice hy B).eventually ht⟩

include h g in
set_option maxHeartbeats 1400000 in
theorem joined (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hM : 2 ≤ M) (hj : n+1 < j-1) (hd : 2*n+6 ≤ orders j+1) :
    ∃ J₀ : ℕ, ∀ {J : ℕ}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
      0 < e → 0 < b → Change.base l y B hh V A₀ J e b u →
      Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
        (fun i => positive (hq (after i)) hκ) (2*M) n (fun i =>
        summed (q (after i)) (layer p q P (after i)) -
          summed (q (after i)) (Line.integral hc (positive (hq i) hκ)
            (orders j) (A₀ i) (layer p q P i))) := by
  obtain ⟨J₀,hu⟩ := compare h g hν hδ v hr hB (by omega : 2 ≤ 2*M) hd
  refine ⟨J₀,?_⟩
  intro J hJ e b u A₀ he hb hA
  have h₁ := origin h g v hr hB hM hj
  have h₂ := hu hJ he hb hA
  exact (h₁.add h₂ (scale_slice h.positive B) (by omega)).congr
    (.of_forall fun i => sub_add_sub_cancel ..)

include h g in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem forward (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hM : 2 ≤ M) (hj : 2*n+12 ≤ j) :
    ∃ J₀ : ℕ, ∀ {J : ℕ}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
      0 < e → 0 < b →
      (∀ᶠ i in slice l y (B+1), Choice β (hh i) J 3 e b u (y i.1) (V i) 0 (A₀ i)) →
      ∃ c > (0:ℝ), ∃ w : ℕ, ∀ᶠ i in slice l y B, ∀ ht : K.push (q i) = q (after i),
        ApproxShifts (hh (after i)) (positive (hq (after i)) hκ) (2*M) c
          (y i.1^(-(w:ℝ))) (y i.1^(n+3))
          (fieldError hh hκ hq (A₀+layer p q P) i ht -
            summed (q (after i)) (stage hc (positive (hq i) hκ)
              (q (after i)) (orders j) ((A₀+layer p q P) i))) := by
  obtain ⟨J₁,h₁⟩ := actual h hr hB hM (by omega : 1 ≤ j) (by omega : n+4 ≤ j)
  obtain ⟨J₂,h₂⟩ := joined h g hν hδ v hr hB hM (by omega : n+4+1 < j-1)
    (by rw [Stream.length_eq]; unfold length; omega)
  let w := strength (orders j) 2
  let w' := strength (orders j) (2*M)
  refine ⟨J₁+J₂+w+w',?_⟩
  intro J hJ e b u A₀ he hb hA
  have h₃ := h₁ (by omega : J₁ ≤ J) he hb hA
  have hs := Residual.subinterval h.positive (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  have hA' := chosen hA
  have ha := chosen (hA.filter_mono hs)
  have h₄ := h₂ (by omega : J₂ ≤ J) he hb ha
  have hw : 2 ≤ w := strength_high ..
  have hw' : 2 ≤ w' := (by omega : 2 ≤ 2*M).trans (strength_high ..)
  have hu := base_light h.positive ha he
  have hu' := base_light h.positive hA' he
  have hz := assemble h hν hδ hr hB hM
    (hu.lower (by omega : w ≤ 2*J)) (small_layer h g hB hw)
    (next h.positive (hu'.lower (by omega : 2 ≤ 2*J)))
    (next h.positive (small_layer h g (by positivity : 0 < B+1) le_rfl))
    (hu.lower (by omega : w' ≤ 2*J)) (small_layer h g hB hw') h₃ h₄
  obtain ⟨c,hc',u',he'⟩ := hz.finish (n := n+3) (scale_slice h.positive B)
  refine ⟨c,hc',u',?_⟩
  filter_upwards [he'] with i hi ht
  rwa [excess_eq hc hκ hq hh j _ i ht] at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
