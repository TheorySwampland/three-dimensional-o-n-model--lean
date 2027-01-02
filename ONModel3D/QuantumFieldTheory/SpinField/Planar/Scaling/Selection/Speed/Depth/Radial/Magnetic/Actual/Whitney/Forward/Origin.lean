module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Compare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Express the original forward trial through its radial integral. Transport the normalized error to the neighboring law. -/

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

omit [Nonempty A] in
theorem terms_stage (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : ∀ i, Lower (p i) κ) (S : ℕ → ℕ) (j : ℕ) (i : Time)
    (W : Update.Power.Pair A (S i.1)) :
    (terms hc hκ hp S j i W).1 =
      stage hc (positive (hp i) hκ) (p (after i)) (orders j) W.1 := by
  rcases W with ⟨V,G⟩
  rw [terms,Polynomial.pieces,Prod.fst_sum]
  rfl

include g in
set_option maxHeartbeats 1000000 in
theorem trial (v : Setting ν δ hc β l y p S)
    (hB : 0 < B) (hM : 2 ≤ M) (hj : n < j-1) :
    ∀ᶠ i in slice l y B, ∀ ht : K.push (p i) = p (after i),
      NormLE (p (after i)) (2*M) (y i.1^n)
        (fieldError hhp hκ hp P i ht -
          summed (p (after i)) (stage hc (positive (hp i) hκ)
            (p (after i)) (orders j) (P i))) := by
  obtain ⟨_,_,h₀⟩ := g.high
  obtain ⟨c,hc',h₁⟩ := (h₀ B hB).field (2*M) (by omega)
  obtain ⟨w,hw,h₂⟩ := g.field M hM B hB
  have hy := scale_slice v.positive B
  filter_upwards [h₁,h₂,g.converges B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy hj 4] with i ha hb hv hi hu hs ht
  have hf := Residual.norm_bound (positive (hp (after i)) hκ) (by omega : 1 ≤ M) hw (hb ht)
  have hg := Residual.norm_difference (positive (hp (after i)) hκ) (by omega : 1 ≤ M) hc'
    (H := (terms hc hκ hp S j i (pair (S := S) P Gp i)).1) ha hv
  have hz := hf.sub hg (by omega)
  rw [sub_sub_sub_cancel_right,terms_stage] at hz
  exact hz.mono (by linarith only [hs,pow_le_pow_of_le_one hi.le hu (Nat.sub_le j 1)])

include h g in
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem origin (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hM : 2 ≤ M) (hj : n+1 < j-1) :
    Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
      (fun i => positive (hq (after i)) hκ) (2*M) n
      (fun i => summed (q (after i)) (layer p q P (after i)) -
        summed (q (after i)) (sharpen (p (after i)) (q (after i))
          (Line.integral hc (positive (hp i) hκ) (orders j) 0 (P i)))) := by
  let T (i : Time) := Line.integral hc (positive (hp i) hκ) (orders j) 0 (P i)
  have h₁ := (v.step (le_refl δ) B hB).mono fun i hi => hi.1
  have hy := scale_slice v.positive B
  obtain ⟨η,_,_,_,hη,_,_,_,hph,_⟩ := hr.resource
  have hphys := Potential.reduce hph hη
  have hk : 2 ≤ 2*(2*M) := by omega
  have hw := strength_high (orders j) (2*(2*M))
  have hp₀ := light g h.positive hB
    (hk.trans hw : 2 ≤ strength (orders j) (2*(2*M)))
  have hT : Light (slice l y B) (p ∘ after) (2*(2*M)) T :=
    Light.line h₁ hr.screen hk (fun i => positive (hp i) hκ)
      (fun i => positive (hp (after i)) hκ)
      (Light.zero _ _ (one_le_two.trans (hk.trans hw))) hp₀
  have hP : Light (slice l y B) (p ∘ after) (2*(2*M)) (P ∘ after) := by
    obtain ⟨e,he,C,hC,hu⟩ := light g h.positive (by positivity : 0 < B+1) hk
    exact ⟨e,he,C,hC,(next_slice h.positive B).eventually hu⟩
  have hr₀ := radial h₁ hphys hr.screen (fun i => positive (hp i) hκ)
    (fun i => positive (hp (after i)) hκ) hhp
    (light g h.positive hB (strength_high (orders j) 2))
  have he : ∀ᶠ i in slice l y B, ∃ c : ℝ,
      NormLE (p (after i)) (2*M) (y i.1^(n+1))
        (summed (p (after i)) (P (after i)-T i) - c • (Hilbert.tests (p (after i))).one) := by
    filter_upwards [hr₀,h₁,trial g v hB hM hj,(hP.lower hk).sum_sub (hT.lower hk)]
      with i hi hv ht hd
    obtain ⟨c,hc'⟩ := hi hv.push
    refine ⟨-c,?_⟩
    simp only [Function.comp_apply] at hd
    rw [hd]
    unfold T
    rw [hc',neg_smul]
    convert ht hv.push using 1
    unfold fieldError
    abel
  let pp := fun i => positive (hp (after i)) hκ
  let qq := fun i => positive (hq (after i)) hκ
  have hz := pass hy (by omega : 2 ≤ 2*M) pp qq (fun i => hh (after i))
    (Column.after_near h hB) (hP.sub hT (by omega)) he
  exact hz.congr (difference pp qq (hP.lower hk) (hT.lower hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
