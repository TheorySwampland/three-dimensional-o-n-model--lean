module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Paired

/-! Both the stationary and the shifted comparison offer genuine
adjacent reports with the same averaged potentials. -/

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

open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Prepared Along family)
open Chain.Scale.Report.Gain.Carrier.Tier (average_carry)
open Chain.Scale.Report.Gain.Joining.Passage (Paired)
open Residual (view atOffset view_after along)
open Meet.Trajectory (Position)

def Offers (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (hκ : 0 < κ)
    (μ : Schedule) (r : Route A (Word A m)) (l : Filter ℕ) (w : ℕ → ℝ)
    (p : ℕ → ℤ → Letters A) (f : ℕ → ℤ → Layers A) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), Along l w (fun s i =>
    ∃ U V, Adjacent β K hκ μ r k d D (p s i) (p s (i+1)) U V ∧
      average β U = family β f s i ∧ average β V = family β f s (i+1))

variable {w : ℕ → ℝ} {P Q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → Layers A}

theorem moving (h : Prepared β K hκ μ r l w P f) : Offers β K hκ μ r l w P f := by
  intro k hk
  obtain ⟨d,hd,C,hC,h⟩ := h.stage k hk
  exact ⟨d,hd,C,hC,fun B => (h B).mono fun s hs i hi => ⟨_,_,hs i hi,rfl,rfl⟩⟩

theorem stationary {z : ℕ → Letters A} {h : ℕ → Layers A}
    (hp : Paired β K hκ μ r l z h) (w : ℕ → ℝ) :
    Offers β K hκ μ r l w (fun i _ => z i) (fun i _ => h i) := by
  intro k hk
  obtain ⟨d,hd,C,hC,h⟩ := hp k hk
  exact ⟨d,hd,C,hC,fun _ => h.mono fun s hs _ _ =>
    ⟨_,_,hs,Residual.invariant_fixed (average_carry β _),rfl⟩⟩

def difference (β : Group3 →* Equiv.Perm A) (P Q : ℕ → ℤ → Letters A)
    (f g : ℕ → ℤ → Layers A) (s : ℕ) (i : ℤ) :=
  Chain.Scale.Report.Gain.Carrier.Relative.variation (P s i) (Q s i) (family β f s i) (family β g s i)

theorem edges {v : Letters A} {n : ℕ} (h : Linked l w n K v κ D P Q)
    (hf : Offers β K hκ μ r l w P f) (hg : Offers β K hκ μ r l w Q g)
    (i : Position l (size D P Q w n)) (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l (Residual.unitScale (size D P Q w n)) B,
      Input β K r μ hκ k d C (view i.val P) (view i.val Q) (view i.val (difference β P Q f g)) s := by
  obtain ⟨d₁,h₁,C₁,hC,hf⟩ := hf k hk
  obtain ⟨d₂,h₂,C₂,_,hg⟩ := hg k hk
  refine ⟨min d₁ d₂,lt_min h₁ h₂,max C₁ C₂,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [along h.positive h.speed h.length i hB hf,
    along h.positive h.speed h.length i hB hg] with s hs ht
  obtain ⟨u,u',hu,he,he'⟩ := hs
  obtain ⟨v,v',hv,hv₁,hv₂⟩ := ht
  unfold Input
  rw [view_after,view_after,view_after]
  refine ⟨u,u',v,v',hu.mono (min_le_left _ _) (le_max_left _ _),
    hv.mono (min_le_right _ _) (le_max_right _ _),?_,?_⟩
  · rw [he,hv₁]
    rfl
  rw [he',hv₂]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
