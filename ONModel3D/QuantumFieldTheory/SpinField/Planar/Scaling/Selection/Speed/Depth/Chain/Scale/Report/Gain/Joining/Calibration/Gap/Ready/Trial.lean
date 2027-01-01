module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Passage

/-! One collection of tests contains every applied exterior word,
delay, reference probability and child variation. The resulting
correction is independent of all of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready

open Network Network.Flow Finset Filter
open Slot (Mass Room)
open Letter.Period.Magnetic
open Report (Step zone)
open Packing (Grid)
open Recovery.Letter (Word)
open Precision.Activity (size residue sum_residue)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Physical (Block)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {m r : ℕ} {u t γ : ℝ} {η : Wide}

local notation "E" => Mass F u

structure Trial (F : Frame κ) (u : ℝ) (A : Type) [Fintype A] (m : ℕ) where
  pad : A
  outside : Family
  far : Mark.Book.Remote F outside
  delay : ℕ
  probability : Law A
  children : Children A (Mass F u) m

namespace Trial

def screen : Screen F (Trial F u A m) where
  outside := Trial.outside
  far := Trial.far
  delay := Trial.delay

def source (T : Trial F u A m) : Children A E m :=
  fun i => residue T.probability (T.children i)

theorem centered (T : Trial F u A m) (i : Grid m) : ∑ a, T.source i a = 0 :=
  sum_residue _ _

end Trial

variable (b : Block F m u t) (h : Room F u η γ) (o : F.Tables) (U : A → Mass F u)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)

def table := b.table (Trial.pad (A := A) (F := F) (u := u) (m := m)) h o Trial.screen U Trial.source Trial.centered

structure Solution (J C : ℝ) where
  edit : Adjustment A E m (Local.border m t)
  fee : edit.fee ≤ J
  output : Children A E m → A → E
  zero : ∀ V, ∑ a, output V a = 0
  bound : ∀ (p : Law A) (V : Children A E m) (y : ℝ), 0 ≤ y → (∀ i, size (V i) ≤ y) →
    size (output (fun i => residue p (V i))) ≤ C * y
  exact : ∀ (T : Trial F u A m) a,
    (∑ i, ∑ w, (table b h o U).variation T i w * (Meet.Terminal.rule hc 0 w).mass a) +
      ∑ w, (table b h o U).base T w * edit.change T.probability T.children w a =
        (table b h o U).test T (output T.source a)

variable {Θ : Type} [Fintype Θ] {Δ σ J C : ℝ}

theorem solution (S : Step F u Δ σ m A Θ) (hs : S.weights.Realizes K S.mark S.r)
    (g : Bundle A E m (Local.border m t) S.r)
    (hg : (g.adjustment S.weights).fee ≤ J)
    (hu : ∀ (T : Trial F u A m) i, g.Represents S.mark i (T.source i)
      ((table b h o U).base T) ((table b h o U).variation T i) ((table b h o U).test T))
    (hb : ∀ (p : Law A) (V : Children A E m) (y : ℝ), 0 ≤ y → (∀ i, size (V i) ≤ y) →
      size (g.output S.weights (fun i => residue p (V i))) ≤ C * y) :
    Nonempty (Solution b h o U hc J C) :=
  ⟨⟨g.adjustment S.weights,hg,g.output S.weights,g.output_zero S.weights,hb,
    fun T => g.external hc hs T.probability T.children _ _ _ (hu T)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready
end
