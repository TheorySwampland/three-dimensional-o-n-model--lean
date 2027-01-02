module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Setting

/-! The common panel keeps the actual polynomial potential intact. Its row is restricted by lifting tests, with the exact detector normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Actual.Residual (slice after view atOffset slot unitScale)
open Actual.Inset (RouteTo)
open Actual.Overlap (Setting Wide)
open Actual.Update (Layers)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n N L : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {r : Route A (Recovery.Letter.Word A m)} {μ : Schedule}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {y w : ℕ → ℝ}
    {S S' R a j j' : ℕ → ℕ} {Z : ℕ → Letters A} {v : Letters A}
    {p q : Time → Letters A} {f : ℕ → Layers A} {D : Detector A X} {x : ℕ → X}
open Actual.Overlap (Trial crop)
open Actual.Overlap.Neighbor (reset reset_small)
open Actual.Jet (Laws Fields Solvers)
open Word.Arm (Sampling)
open Actual.Placement (field row)
open Actual.Reverse (center lift)
open Actual.Update.Ring (Physical Step)

variable {Z₀ : ℕ → ℕ → Letters A} {hz : ∀ s t, Lower (Z₀ s t) κ}
    {hh : ∀ s t, Homogeneous (Z₀ s t)} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {u : ∀ n, Sampling X (n+1)} {b : Solvers Z₀ S X} {ρ : ℝ}
    {Y : Fields X Z₀} {F : Laws A X S}
    {hq : ∀ s, Lower (q s) κ} {hm : ∀ s, Homogeneous (q s)}
    (z : Actual.Jet.Series g R β hc hκ hz hh D hN hs u b ρ Y F)

abbrev trialRow (F : Laws A X S) (R j : ℕ → ℕ) (y : ℕ → ℝ) (x : ℕ → X)
    (n : ℕ) (h : ∀ s, S' s ≤ S (j s)) :=
  crop (S := S ∘ j) (S' := S') h (row F R j y (reset y x) n)

include z

theorem install (t : occurrence l g y R j q Z₀) (he : Setting ν δ hc β l y q S')
    (hr : Physical ν η) (hη : δ ≤ η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (Z₀ s i) (Z₀ s (i+1)) η)
    (h : ∀ s, S' s ≤ S (j s)) (hx : ∀ᶠ s in l, ‖x s‖ ≤ y s^8) (hn : 0 < n)
    (hq : ∀ s, Lower (q s) κ) (hm : ∀ s, Homogeneous (q s)) :
    ∃ T, Trial hc β hκ l y hq hm S'
      (field hκ hz Y R j y (reset y x) n) (trialRow (S' := S') F R j y x n h) T n := by
  unfold occurrence at t
  have ht' : Actual.Overlap.Neighbor.Position l g y R j q Z₀ (reset y x) :=
    ⟨t.scale,t.tends,t.room,reset_small t.scale hx,t.letters⟩
  obtain ⟨v,vt⟩ := Actual.Overlap.Neighbor.attach ht' z hr ht hq hm hn
  exact ⟨_,Actual.Overlap.Trial.crop v vt he.positive hr (fun B hB =>
    (he.step hη B hB).mono fun _ h => h.1) h he.panel hn⟩

theorem exact_row (t : occurrence l g y R j q Z₀)
    (h : ∀ s, S' s ≤ S (j s)) (h₀ : ∀ s, N ≤ S' s) (x : ℕ → X) (hn : 0 < n) :
    ∀ᶠ s in l, let G := trialRow (S' := S') F R j y x n h (s,0)
      center D hN (h₀ s) G = x s ∧
      G = (∑ d ∈ range n, F (j s) (x s) d (R (j s))).comp (lift (h s)) := by
  unfold occurrence at t
  filter_upwards [t.scale.pos,t.tends.eventually (Actual.Polynomial.Series.equations z n)]
    with s hp he
  have hx : y s^8 • reset y x s = x s := smul_inv_smul₀ (pow_pos hp _).ne' _
  have hslot : slot R j (s,0) = R (j s) := by simp [slot]
  simp only [trialRow,crop,row,hslot]
  constructor
  · rw [Actual.Overlap.Neighbor.lift_center]
    exact (he (reset y x s) (y s^8)).2.2 hn |>.trans hx
  rw [Actual.Polynomial.Series.identify z,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
