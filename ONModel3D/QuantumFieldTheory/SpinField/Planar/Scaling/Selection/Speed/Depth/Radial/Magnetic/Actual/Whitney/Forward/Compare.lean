module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Mount.Representative
import Mathlib.Tactic.Positivity

/-! Compare the marked columns on the actual trial line, keeping a common lower bound on the required input moment. -/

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

include g in
theorem light (hy : PositiveScale l y) (hB : 0 < B) (hk : 2 ≤ k) :
    Light (slice l y B) p k P := by
  obtain ⟨_,_,hu⟩ := g.small
  obtain ⟨e,he,hP⟩ := (hu B hB).field k hk
  have hs := scale_slice hy B
  refine ⟨e,he,1,one_pos,?_⟩
  filter_upwards [hP,hs.pos,hs.zero.eventually_le_const one_pos] with i hi ht hu
  exact hi.mono le_rfl le_rfl (pow_le_one₀ ht.le hu)

include g in
theorem multiple (hy : PositiveScale l y) (hB : 0 < B) (hk : 2 ≤ k) (t : ℝ) :
    ∃ e > (0:ℝ), ∀ᶠ i in slice l y B, Decays (p i) k e (y i.1^5) (t • P i) ∧
      Decays (p i) k e (y i.1^5) (P i) := by
  obtain ⟨_,_,hu⟩ := g.small
  obtain ⟨e,he,hP⟩ := (hu B hB).field k hk
  have hs := scale_slice hy B
  refine ⟨e,he,?_⟩
  filter_upwards [hP,hs.pos,hs.zero.eventually_le_const one_pos,
    absorb_nat hs (by decide : 5 < 7) |t|] with i hi ht hu hv
  exact ⟨(hi.scale t).mono le_rfl le_rfl hv,
    hi.mono le_rfl le_rfl (pow_le_pow_of_le_one ht.le hu (by decide : 5 ≤ 7))⟩

omit [Nonempty A] in
theorem base_light (hy : PositiveScale l y)
    (hA : Change.base l y B hh V A₀ J e b u) (he : 0 < e) :
    Light (slice l y B) q (2*J) A₀ := by
  have hs := scale_slice hy B
  refine ⟨e,he,1,one_pos,?_⟩
  filter_upwards [hA,hs.pos,hs.zero.eventually_le_const one_pos] with i hi ht hu
  exact hi.1.mono le_rfl le_rfl (pow_le_one₀ ht.le hu)

include h g in
set_option maxHeartbeats 900000 in
theorem node (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hk : 2 ≤ k) (hd : 2*n+6 ≤ d+1) :
    ∃ J₀ : ℕ, ∀ {J}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
      0 < e → 0 < b → Change.base l y B hh V A₀ J e b u →
      ∀ t : ℝ, ∀ᶠ i in slice l y B, NormLE (q (after i)) k (y i.1^n)
        (summed (q (after i)) (sharpen (p (after i)) (q (after i))
          (Column.finite hc (positive (hp i) hκ) (d+1) (t • P i) (P i))) -
        summed (q (after i)) (Column.finite hc (positive (hq i) hκ) (d+1)
          (A₀ i + t • layer p q P i) (layer p q P i))) := by
  obtain ⟨J₀,hJ₀,ht⟩ := marked hν hδ h v hr hB (d+1) k n hk hd
  refine ⟨J₀,?_⟩
  intro J hJ e b u A₀ he hb hA t
  obtain ⟨c,hc',hp₀⟩ := multiple g h.positive hB (by omega : 2 ≤ 2*J₀) t
  have hu := ht (min e c) (lt_min he hc') b hb u A₀ (fun i => t • P i) P
    (hA.mono fun i hi => ⟨hi.1.mono (Nat.mul_le_mul_left 2 hJ) (min_le_left ..)
      le_rfl,hi.2.mono (Nat.mul_le_mul_left 2 hJ) le_rfl le_rfl⟩)
    (hp₀.mono fun i hi => ⟨hi.1.mono le_rfl (min_le_right ..) le_rfl,
      hi.2.mono le_rfl (min_le_right ..) le_rfl⟩)
  filter_upwards [hu] with i hi
  simpa only [column,Potential.Change.sharpen_smul,Column.finite,layer] using hi

include h g in
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem compare (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hk : 2 ≤ k) (hd : 2*n+6 ≤ d+1) :
    ∃ J₀ : ℕ, ∀ {J}, J₀ ≤ J → ∀ {e b : ℝ} {u : ℕ} {A₀ : Time → Layers A},
      0 < e → 0 < b → Change.base l y B hh V A₀ J e b u →
      Shift (slice l y B) (fun i => y i.1) (fun i => hh (after i))
        (fun i => positive (hq (after i)) hκ) k n (fun i =>
        summed (q (after i)) (sharpen (p (after i)) (q (after i))
          (Line.integral hc (positive (hp i) hκ) d 0 (P i))) -
        summed (q (after i)) (Line.integral hc (positive (hq i) hκ) d (A₀ i) (layer p q P i))) := by
  obtain ⟨J₀,h₀⟩ := node h g hν hδ v hr hB hk hd
  let w := strength d 2
  refine ⟨max J₀ w,?_⟩
  intro J hJ e b u A₀ he hb hA
  have hw : 2 ≤ w := strength_high d 2
  have hp₀ := light g h.positive hB hw
  have hq₀ := hp₀.move (by omega) (fun i => positive (hp i) hκ) (fun i => positive (hq i) hκ)
  have h₁ := (v.step (le_refl δ) B hB).mono fun _ hi => hi.1
  have h₂ := (h.step (le_refl δ) B hB).mono fun _ hi => hi.1
  have h₃ := (base_light h.positive hA he).lower (show w ≤ 2*J by omega)
  let X (t : ℕ) (i : Time) := Column.finite hc (positive (hp i) hκ) (d+1)
    (0+(t:ℝ) • P i) (P i)
  let Y (t : ℕ) (i : Time) := Column.finite hc (positive (hq i) hκ) (d+1)
    (A₀ i+(t:ℝ) • layer p q P i) (layer p q P i)
  refine weighted (p := p ∘ after) (q := q ∘ after)
    (S := range (d+1)) (F := X) (G := Y) (r := Line.node d)
    (scale_slice h.positive B) (by omega) ?_ ?_ ?_
  · intro t _
    have hx : Light (slice l y B) (p ∘ after) 2 (X t) :=
      Light.column h₁ hr.screen le_rfl (fun i => positive (hp i) hκ)
        (fun i => positive (hp (after i)) hκ)
        ((Light.zero _ _ (one_le_two.trans hw)).add (hp₀.scale (t:ℝ)) (by omega)) hp₀
    exact hx.move one_le_two (fun i => positive (hp (after i)) hκ)
      (fun i => positive (hq (after i)) hκ)
  · intro t _
    exact Light.column h₂ hr.screen le_rfl (fun i => positive (hq i) hκ)
      (fun i => positive (hq (after i)) hκ) (h₃.add (hq₀.scale (t:ℝ)) (by omega)) hq₀
  intro t _
  simpa only [X,Y,zero_add,Function.comp_apply] using h₀ ((le_max_left ..).trans hJ) he hb hA (t:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
