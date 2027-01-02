module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Lengths

/-! Read an entire unscaled pullback over one selected lower time. Both visits use the same marks, cutoff and initial coordinate basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

open Critical Filter Reference PowerSeries WordJet Asymptotics
open Meet (PositiveScale BoundedCoeff window depth)
open Meet.Weight (actual Room)
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Actual Potential Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Translates)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report (layers)
open Lag.Recenter (row Follows Span)
open Lag (marks volume)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    {d : Directions p B} {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A))} {δ : ℕ → X}
    {N : ℕ → ℕ}

variable {σ : Type*} {l : Filter σ} {s j i : σ → ℕ} {y z : σ → X}
    {ι : Type} (F : Flow.Frame ι) {b : ℕ}

local notation "t₀" => fun u => s u - j u
local notation "t₁" => fun u => s u - j u + 1
local notation "s₁" => fun u => s u + 1
local notation "aa" => w ∘ s

theorem Data.pulled (h : Data d mark U R δ J N) (hs : Span l g w b s j)
    (hb : 2 ≤ b) (hj : j = depth w b ∘ s) (hi : ∀ᶠ u in l, 4*i u ≤ j u)
    (hy : y =O[l] (w ∘ s)) (hz : ∀ᶠ u in l, ‖z u‖ ≤ 1) (k : Fin F.ends.count) :
    Compared l (w ∘ s)
      (fun u => Lag.pull B.toBasis (row R s j u)
        (raw d mark (marks F (i u) (j u) k) (s u-j u) (j u)) (δ (s u)+y u) (z u))
      (fun u => Lag.pull B.toBasis (row R s₁ j u)
        (raw d mark (marks F (i u) (j u) k) (s u-j u+1) (j u)) (y u) (z u)) := by
  obtain ⟨A₀,T,hT,hsrc⟩ := h.source
  obtain ⟨V,hf,hv,ho,ht,htr⟩ := h.motion
  obtain ⟨c,c',hc⟩ := fitted_both F hs h.speed h.broad h.late h.uniform h.nonneg h.wide hb hj hi
  have he := both hs h.speed h.broad h.late h.uniform h.nonneg hb hj
  have hv₀ := hs.earlier h.speed h.broad
  have hv₁ := h.shifted.comp hv₀
  let W := fun u => marks F (i u) (j u) k
  have hc₀ : ∀ᶠ u in l, Fits w S c (s u-j u) (j u) (W u) :=
    hc.mono fun _ h => (h k).1
  have hc₁ : ∀ᶠ u in l, Fits w S c' (s u-j u+1) (j u) (W u) :=
    hc.mono fun _ h => (h k).2
  have h₁ : ∀ᶠ u in l, window w (s u-j u) ≤ 2*window (w ∘ s) u :=
    he.mono fun _ h => (h _ (Finset.mem_insert_self ..)).1
  have h₂ : ∀ᶠ u in l, window w (s u-j u+1) ≤ 2*window (w ∘ s) u :=
    he.mono fun _ h => (h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  exact pull B.toBasis
    (P := fun u => raw d mark (W u) (s u-j u) (j u))
    (Q := fun u => raw d mark (W u) (s u-j u+1) (j u))
    h.speed h.broad h.late h.uniform h.nonneg h.next h.growth h.zero
    hf h.small hv ho ht htr hs hy hz
    (fun a => controlled d mark h.speed hT hsrc h.baseline h.at_zero h.law a hv₀ h₁ hc₀)
    (fun a => controlled d mark h.speed hT hsrc h.baseline h.at_zero h.law a hv₁ h₂ hc₁)
    (Insert.small d mark h.speed h.shifted hv₀ h.rebased hc₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
