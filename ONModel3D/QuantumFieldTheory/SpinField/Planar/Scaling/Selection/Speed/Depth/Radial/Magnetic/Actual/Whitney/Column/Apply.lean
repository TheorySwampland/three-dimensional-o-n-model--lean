module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Reserve
import Mathlib.Tactic.Positivity

/-! Consume a common panel comparison at the zero observation radius and pass to the uncentered infinite column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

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

include h in
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem apply (v : Setting ν δ hc β l y p S) (hr : Overlap.Uniform ν δ)
    (hB : 0 < B) (hk : 2 ≤ k) {J₀ : ℕ}
    (htr : Change.Transfer hc hκ hp hq hh l y B V d k (n+1) J₀)
    (h₀ : J₀ ≤ J) (hj : order d (2*k) ≤ J)
    (he : 0 < e) (hb : 0 < b)
    (ha : Change.base l y B hh V A₀ J e b u)
    (hP : ∀ᶠ i in slice l y B, Decays (p i) (2*J) e (y i.1^5) (P i) ∧
      Decays (p i) (2*J) e (y i.1^5) (U i)) :
    ∀ᶠ i in slice l y B, NormLE (q (after i)) k (y i.1^n)
      (summed (q (after i)) (sharpen (p (after i)) (q (after i))
        (column hc hp hκ (d+1) P U i)) -
        summed (q (after i)) (column hc hq hκ (d+1)
          (fun j => A₀ j + sharpen (p j) (q j) (P j))
          (fun j => sharpen (p j) (q j) (U j)) i)) := by
  obtain ⟨L,hL,htr⟩ := htr
  have hy := scale_slice h.positive B
  let s := Scope.size (fun i : Time => y i.1) (fun _ => 0) 0
  have hs : Panel (slice l y B) (fun i => y i.1) s :=
    Scope.panel hy (r := fun _ => 0) (by simpa using Meet.Taylor.slow_const hy 0) 0
  have hR := (hs.combined hy m).multiple hy hL
  obtain ⟨c,hc',C,hC,hv⟩ := reserve h v hr hB hk he hj
  have hl := limit (hc := hc) hy hs hR (fun i => Change.room hL m (s i)) hk hc' hC
    (p := p) (q := q) (p' := p ∘ after) (q' := q ∘ after)
    (fun i => positive (hp i) hκ) (fun i => positive (hp (after i)) hκ)
    (fun i => positive (hq i) hκ) (fun i => positive (hq (after i)) hκ)
    (after_near h hB) (d+1) n
  filter_upwards [htr h₀ he hb ha tendsto_id hs,hl,hv,ha,hP] with i h₁ h₂ h₃ h₄ h₅
  obtain ⟨hx,hy'⟩ := h₁ (by simp : Update.Clip.reach d * 0 ≤ s i) h₅.1
  obtain ⟨hf,hg⟩ := h₃ _ _ _ h₄.1 h₅.1 h₅.2
  exact h₂ _ _ _ _ hf hg (hx.marked (hy' h₅.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
