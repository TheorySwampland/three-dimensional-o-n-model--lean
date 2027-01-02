module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Coverage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Focus

/-! Return the original physical measurement and the paid spherical centers in a single chart for all assignments and real samples. -/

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

open Frozen (View)
open Frozen.Native (experiment Location start)
open Frozen.Native.Anchor (Room read)
open Network.Flow (Wide Family)
open Network.Flow.Slot (scale_lattice scale_le_one)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Translation.Reversal.Direct
open Function (update)

variable {i : ℕ} (g : Scheme F u r H δ m i)

theorem Delivered.refocused (h : Delivered m H (domain m N) N (S ∪ W) L)
    (hw : W ∈ starts (grid (domain m N 1) g.geometry.positive.le)
      (seedRegister m S) (domain m N 1))
    (hS : S ⊆ domain m N 1) (hs : S ⊆ StatisticalMechanics.move v (Translation.window n)) (hp : S.card ≤ p)
    (hk : 1 ≤ K) (hH : 32*H+32 ≤ K) (hb : 64*(width m:ℝ) ≤ K) (hf : 96 ≤ K)
    (hF : 1 < F.ratio.val) (hB : 0 < B) (hu : B ≤ 1) (l : ℕ) :
    ∃ (v₁ : Site) (k : ℕ), l ≤ k ∧
      ∃ (M : Finset Site) (hl : Location m (level L) u r (slots (S ∪ W) L) M)
        (hq : Room F m (level L) u r (slots (S ∪ W) L) (focus m (level L) r (scale F k) v₁) B),
      (∀ {η : Wide} {y : Stack.Tape} {V : Family → ℝ},
        Stack.Matches F η y V → Invariant F V →
        ∀ z : Acceleration.Support.Space F u r (S ∪ W), ∀ x : View F u r,
          experiment g η N y z L x = read g hl hq hu η y (update x (Frozen.Native.start (S ∪ W)) z)) ∧
      ∀ (ℓ : ℕ) (z : Space),
        let w := focused m (level L) ℓ (scale F k) g.geometry.step v₁ z
        ∃ a b : Cloud,
          (∀ D : ℝ, 0 < D → D ≤ 1 →
            a.cost D ≤ pinFee F m l p H r u B*(n+1) + levelFee m*((W.card:ℝ)+volume L)) ∧
          Growth a b (((W.card:ℝ)+2*degree L)*tax K) ∧
          Holds w b (slots (S ∪ W) L) := by
  obtain ⟨v₁,k,hk',hfit,hcloud⟩ := h.coverage g hw hS hs hp hk hH hb hf hF hB l
  obtain ⟨M,hl⟩ := Frozen.Native.delivered g (Frozen.Native.last h)
  have hq : Room F m (level L) u r (slots (S ∪ W) L) (focus m (level L) r (scale F k) v₁) B :=
    ⟨scale_le_one F k,⟨_,scale_lattice F k⟩,hfit⟩
  refine ⟨v₁,k,hk',M,hl,hq,?_,hcloud⟩
  intro η y V hy hV z x
  exact congrFun (Frozen.Native.Anchor.rescale g hl hq hu hy hV (Frozen.Native.level_le h))
    (update x (Frozen.Native.start (S ∪ W)) z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
