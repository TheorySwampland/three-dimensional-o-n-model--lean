module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Start.Action


/-! The ordinary finite-depth word expansion stays inside the narrower chamber. Including that chamber into the original one gives exactly the full update at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

variable (S : Step F u Δ σ m A Θ) (K : Reference.Channel (width m) A)
    {c : ℝ} (h : q ≤ u) (hr : Report.Region S.grading u q S.r c)

def raw (Y : A → Mass F u) : ℕ → A → Mass F u
  | 0 => Y
  | j+1 => Full.update S K (raw Y j)

def narrow (hr : Report.Region S.grading u q S.r c) :
    Layout F u q (Report.zone m S.r).card :=
  hr.layout (Report.zone m S.r) (Finset.Subset.refl _) (fun _ => false)

def track (X : A → Mass F q) : ℕ → A → Mass F q
  | 0 => X
  | j+1 => fun c => ∑ a : Full.Child m S.r → A, Full.probability K c a •
      (narrow S hr).product S.η S.protect S.region.small
        (fun i => widen h S.η (track X j (a i)))

theorem track_eq (X : A → Mass F q) (j : ℕ) :
    widen h S.η ∘ track S K h hr X j = raw S K (widen h S.η ∘ X) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext c
    rw [Function.comp_apply,track,map_sum,raw,Full.update,← ih]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul,widen_product h S.η S.protect (narrow S hr) (Full.layout S) rfl rfl S.region.small]
    rfl

variable {γ : ℝ} {η : Wide} (h₀ : Flow.Slot.Room F q η γ) (p₀ : Flow.Slot.Placement F q)
    (h₁ : Flow.Slot.Room F u η γ) (p₁ : Flow.Slot.Placement F u)

theorem widen_start (a Δ : ℝ) :
    widen h η ∘ Start.initial (A := A) h₀ p₀ a Δ =
      Start.initial (A := A) h₁ p₁ a Δ := by
  funext w
  have he : widen h η (Report.vacuum F q η) = Report.vacuum F u η :=
    reprice_vacuum h (le_refl η.val)
  have hs (i : Fin 2) : widen h η (Start.spin h₀ p₀ Δ i) = Start.spin h₁ p₁ Δ i := by
    rw [Start.spin,Start.spin,map_smul,widen_point]
    rfl
  simp only [Function.comp_apply,Start.initial,Start.seed,map_smul,map_add,map_sum,he,hs]

variable {b : Step F u Δ σ m (A × Tag.Bits) Θ}
    {L : Reference.Channel (width m) (A × Tag.Bits)}

theorem track_initial (hr : Report.Region b.grading u q b.r c)
    (h₀ : Flow.Slot.Room F q b.η γ) (h₁ : Flow.Slot.Room F u b.η γ) (a : ℝ) (j : ℕ) :
    widen h b.η ∘ track b L h hr (Start.initial h₀ p₀ a Δ) j =
      raw b L (Start.initial h₁ p₁ a Δ) j := by
  rw [track_eq,widen_start h h₀ p₀ h₁ p₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
