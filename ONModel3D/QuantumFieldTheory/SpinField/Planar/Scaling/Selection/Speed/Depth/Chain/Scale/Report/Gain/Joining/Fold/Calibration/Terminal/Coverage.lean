module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Support
import Mathlib.Tactic.Linarith

/-! Choose one common physical screen. Its initial charge and its growth are uniform in the length of the delivered history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow tax_nonneg)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m} {a b : Cloud}

set_option maxHeartbeats 1100000

open Fair (SlotIndex degree volume)
open Frozen.Native (slots level)
open Frozen.Native.Anchor (focus Fits)
open Spherical.Atlas.Gap (outerCost outerCost_pos)
open Spherical.Atlas (Space)
open StatisticalMechanics (move)
open Network.Flow (Frame)
open Network.Flow.Slot (scale)
open Acceleration.Cluster (Scheme)
open Translation.Attach (starts)
open Translation.Packet (grid seedRegister)
open Translation.Reversal.Direct (domain)
open Real (log)

variable {κ : Type} {F : Frame κ} {L : Finset SlotIndex}
    {B D : ℝ} {v : Site} {l n p : ℕ} {E : Finset Site}

variable {i : ℕ} (g : Scheme F u r H δ m i)

theorem Delivered.coverage (h : Delivered m H (domain m N) N (S ∪ W) L)
    (hw : W ∈ starts (grid (domain m N 1) g.geometry.positive.le)
      (seedRegister m S) (domain m N 1))
    (hS : S ⊆ domain m N 1) (hs : S ⊆ StatisticalMechanics.move v (Translation.window n)) (hp : S.card ≤ p)
    (hk : 1 ≤ K) (hH : 32*H+32 ≤ K) (hb : 64*(width m:ℝ) ≤ K) (hf : 96 ≤ K)
    (hF : 1 < F.ratio.val) (hB : 0 < B) (l : ℕ) :
    ∃ (v₁ : Site) (k : ℕ), l ≤ k ∧
      Fits m (level L) u r (slots (S ∪ W) L) (focus m (level L) r (scale F k) v₁) B ∧
      ∀ (ℓ : ℕ) (z : Space),
        let w := focused m (level L) ℓ (scale F k) g.geometry.step v₁ z
        ∃ a b : Cloud,
          (∀ D : ℝ, 0 < D → D ≤ 1 →
            a.cost D ≤ pinFee F m l p H r u B*(n+1) + levelFee m*((W.card:ℝ)+volume L)) ∧
          Growth a b (((W.card:ℝ)+2*degree L)*tax K) ∧
          Holds w b (slots (S ∪ W) L) := by
  obtain ⟨v₁,E,he,hc,hn,hd,hv⟩ := add_anchor hS hs
  have hE := h.diameter_bound g.geometry hw he hn hd hv
  obtain ⟨k,hk',hfit,hscale⟩ := choose_focus F g.geometry hF hB l (L := L)
    (S := S) (W := W) (v := v₁) (n := n) hE
  refine ⟨v₁,k,hk',hfit,?_⟩
  intro ℓ z w
  let a := startCloud w E
  have h₀ : w.Marks a 0 E := start_marks w E
  have ha : w.Marks a 0 S := fun x hx => h₀ x (he hx)
  have ht := final_anchor h₀.guard (show (E ∩ domain m N 1).Nonempty from
    hn.mono (subset_inter Subset.rfl hd)) (by linarith only [g.geometry.broad])
  obtain ⟨b,hg,hinit,hslots⟩ := h.attach g hw ha ht hk hH hb hf
  refine ⟨a,b,fun D hD hD' => pin_fee (hc.trans (Nat.succ_le_succ hp)) hv
    (hscale ℓ z D hD hD'),hg,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact hinit
  exact hslots _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
