module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Combine the actual base update with the displaced response at the same representative, retaining the translation remainder. -/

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
open NonGaussian

def excess (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (hh : ∀ i, Homogeneous (q i)) (j : ℕ) (V : Time → Layers A) (i : Time) :=
  if ht : K.push (q i) = q (after i) then fieldError hh hκ hq V i ht -
    summed (q (after i)) (stage hc (positive (hq i) hκ) (q (after i)) (orders j) (V i))
  else 0

theorem excess_eq (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ i, Lower (q i) κ) (hh : ∀ i, Homogeneous (q i))
    (j : ℕ) (V : Time → Layers A) (i : Time) (ht : K.push (q i) = q (after i)) :
    excess hc hκ hq hh j V i = fieldError hh hκ hq V i ht -
      summed (q (after i)) (stage hc (positive (hq i) hκ) (q (after i)) (orders j) (V i)) := by
  rw [excess,dite_eq_left ht]

include h in
set_option maxHeartbeats 1100000 in
theorem actual (hr : Overlap.Uniform ν δ) (hB : 0 < B)
    (hM : 2 ≤ M) (hj : 1 ≤ j) (hn : n ≤ j) :
    ∃ J₀ : ℕ, ∀ {J : ℕ}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
      0 < e → 0 < b →
      (∀ᶠ i in slice l y (B+1), Choice β (hh i) J 3 e b u (y i.1) (V i) 0 (A₀ i)) →
      Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
        (fun i => positive (hq (after i)) hκ) (2*M) n (excess hc hκ hq hh j A₀) := by
  obtain ⟨η,_,ξ,_,hη,_,hξ,_,hph,_,hfx,_⟩ := hr.resource
  have hu := Update.Forward.physical hph hfx hc r h.kernel β h.respects hκ h.small j M hj (by omega)
  obtain ⟨J₀,h₀⟩ := Stream.forward h (le_min hη hξ) hu hB
  refine ⟨J₀,?_⟩
  intro J hJ e b u A₀ he hb hA
  have hA' : ∀ᶠ i in slice l y (B+1), Choice β (hh i) J 3 e b u (y i.1)
      (V i) ((0 : Time → Layers A) i) (A₀ i) := hA
  obtain ⟨c,hc',v,ht⟩ := h₀ hJ he hb hA'
  refine Shift.make (u := v) hc' ?_
  have hy := scale_slice h.positive B
  filter_upwards [ht,h.step (le_refl δ) B hB,hy.pos,hy.zero.eventually_le_const one_pos]
    with i hi hv hy' hu
  rw [excess_eq hc hκ hq hh j A₀ i hv.1.push]
  have he' := (hi hv.1.push).mono le_rfl le_rfl (pow_le_pow_of_le_one hy'.le hu hn)
  simp only [zero_add,terms_stage,Pi.zero_apply] at he'
  exact he'

include h in
set_option maxHeartbeats 1200000 in
theorem join (hr : Overlap.Uniform ν δ) (hB : 0 < B)
    (h₁ : Light (slice l y B) q (strength (orders j) 2) A₀)
    (h₂ : Light (slice l y B) q (strength (orders j) 2) U)
    (h₃ : Light (slice l y B) (q ∘ after) 2 (A₀ ∘ after))
    (h₄ : Light (slice l y B) (q ∘ after) 2 (U ∘ after))
    (h₅ : Light (slice l y B) (q ∘ after) 2 (fun i =>
      Line.defect hc (positive (hq i) hκ) (q (after i)) (orders j) (A₀ i) (U i))) :
    ∀ᶠ i in slice l y B, ∃ c : ℝ,
      excess hc hκ hq hh j (A₀+U) i =
        excess hc hκ hq hh j A₀ i + (summed (q (after i)) (U (after i)) -
          summed (q (after i)) (Line.integral hc (positive (hq i) hκ)
            (orders j) (A₀ i) (U i))) -
        summed (q (after i)) (Line.defect hc (positive (hq i) hκ) (q (after i))
          (orders j) (A₀ i) (U i)) + c • (Hilbert.tests (q (after i))).one := by
  obtain ⟨η,_,_,_,hη,_,_,_,hph,_⟩ := hr.resource
  have hstep := (h.step (le_refl δ) B hB).mono fun _ hi => hi.1
  have hd := displaced hstep (Potential.reduce hph hη) hr.screen (fun i => positive (hq i) hκ)
    (fun i => positive (hq (after i)) hκ) hh h₁ h₂ h₅
  have hl := (h₁.lower (strength_high ..)).sum_add (h₂.lower (strength_high ..))
  filter_upwards [hd,hl,h₃.sum_add h₄,hstep] with i hd hl hu hs
  obtain ⟨c,hc'⟩ := hd hs.push
  refine ⟨c,?_⟩
  simp only [Function.comp_apply] at hu
  rw [excess_eq hc hκ hq hh j _ i hs.push,excess_eq hc hκ hq hh j _ i hs.push,hc']
  simp only [fieldError,Pi.add_apply,hu,hl,map_add]
  abel

omit [Nonempty A] in
theorem Shift.constant (hy : PositiveScale l y) {B : ℝ}
    {X Y : ∀ i : Time, Hilbert (q (after i))}
    (h : Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) k n X) (hk : 1 ≤ k)
    (he : ∀ᶠ i in slice l y B, ∃ c : ℝ, Y i = X i + c • (Hilbert.tests (q (after i))).one) :
    Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) k n Y := by
  have h₀ := scale_slice hy B
  have hg : Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) k n (fun i => Y i-X i) := by
    refine Shift.of_norm _ _ ?_
    filter_upwards [he,h₀.pos] with i hi hu
    obtain ⟨c,hc'⟩ := hi
    refine ⟨c,?_⟩
    rw [hc',add_sub_cancel_left,sub_self]
    exact (NormLE.zero _ _).mono (pow_nonneg hu.le _)
  exact (h.add hg h₀ hk).congr (.of_forall fun i => by abel)

include h in
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
theorem assemble (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (hr : Overlap.Uniform ν δ) (hB : 0 < B)
    (hM : 2 ≤ M)
    (h₁ : Light (slice l y B) q (strength (orders j) 2) A₀)
    (h₂ : Light (slice l y B) q (strength (orders j) 2) U)
    (h₃ : Light (slice l y B) (q ∘ after) 2 (A₀ ∘ after))
    (h₄ : Light (slice l y B) (q ∘ after) 2 (U ∘ after))
    (h₅ : Light (slice l y B) q (strength (orders j) (2*M)) A₀)
    (h₆ : Light (slice l y B) q (strength (orders j) (2*M)) U)
    (h₇ : Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) (2*M) n (excess hc hκ hq hh j A₀))
    (h₈ : Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) (2*M) n (fun i =>
        summed (q (after i)) (U (after i)) - summed (q (after i))
          (Line.integral hc (positive (hq i) hκ) (orders j) (A₀ i) (U i)))) :
    Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) (2*M) n (excess hc hκ hq hh j (A₀+U)) := by
  have hy := scale_slice h.positive B
  obtain ⟨η,_,_,_,hη,_,_,_,hph,_⟩ := hr.resource
  have hstep := (h.step (le_refl δ) B hB).mono fun _ hi => hi.1
  obtain ⟨hf,hg⟩ := defect hstep (Potential.reduce hph hη) hr.screen hy hν hδ
    (fun i => positive (hq i) hκ) (fun i => positive (hq (after i)) hκ)
    (fun i => hh (after i)) (by omega : 1 ≤ M) n h₅ h₆
  have hk : 1 ≤ 2*M := by omega
  exact Shift.constant (hκ := hκ) (hq := hq) h.positive ((h₇.add h₈ hy hk).sub hg hy hk) hk
    (join h hr hB h₁ h₂ h₃ h₄ hf)

include h g in
theorem small_layer (hB : 0 < B) (hk : 2 ≤ k) :
    Light (slice l y B) q k (layer p q P) :=
  (light g h.positive hB hk).move (by omega) (fun i => positive (hp i) hκ)
    (fun i => positive (hq i) hκ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
