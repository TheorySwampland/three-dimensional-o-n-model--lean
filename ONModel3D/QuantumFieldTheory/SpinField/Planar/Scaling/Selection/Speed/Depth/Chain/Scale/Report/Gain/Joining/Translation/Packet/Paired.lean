module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Prefix

/-! Use the finite comparison only on reachable branches of bounded total order, sharing the same terminal and activation budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
open Attach (Launch)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {s : ℝ} {F : Test A} {x : Launch T F s b c ℓ a} {y : Launch T' F s b c ℓ a}
    {R : Register Site} {W : Finset Site} {φ ψ : Finset Site → Leaf}

theorem Prefix.paired (h₁ : Prefix m H U R n k x φ) (h₂ : Prefix m H U' R n k y ψ)
    (geo : Geometry m H r u δ) (hb : 0 ≤ b) (hn : n ≤ ℓ+1)
    (hp : (R.current 0).card ≤ p) (hh : options m H (p+k) k ≤ h)
    (hr : Packet.inside (R.current 0) B) (hB : (k+1:ℝ)*H ≤ B)
    (hT : contains T.zone (width m*B + radius m H k))
    (hT' : contains T'.zone (width m*B + radius m H k))
    (hU : Room m H B k U 1 n) (hU' : Room m H B k U' 1 n)
    (he : ∀ W ∈ x.active k, ∀ j, j+W.card ≤ k →
      Match m H U 1 (root m (R.current 0) W) (remaining T h₁.positive R W)
        n j ℓ e h b c (φ W) (ψ W)) :
    Launch.Paired x y p k (capacity H) (e+k) h := by
  have hc := chart geo h₁.initial h₂.initial (h₂.roots.trans h₁.roots.symm)
    (by rw [h₁.roots]; exact hr) hB hT'
  have hc' := chart geo h₂.initial h₁.initial (h₁.roots.trans h₂.roots.symm)
    (by rw [h₂.roots]; exact hr) hB hT
  refine ⟨by rw [h₁.initial]; exact grid_capacity ..,by rw [h₁.roots]; exact hp,
    ⟨_,hc⟩,⟨_,hc'⟩,fun W hw j hj => ?_⟩
  have hw' := hc.subset (le_refl k) hw
  have hm := h₁.inside geo hw hr hB ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hU.large)
  have hl : (root m (R.current 0) W).card + j ≤ p+k := by
    unfold root
    have hh := card_union_le (R.current 0) W
    have hi := card_image_le (s := R.current 0 ∪ W) (f := Block.index 0 m)
    omega
  rw [h₁.jet_eq hw,h₂.jet_eq hw']
  exact (he W hw j hj).early geo hb hh hU hU' (h₁.initial_shared h₂ hT hT' hm)
    hm (by omega) hl (h₁.regular W hw) (h₂.regular W hw') hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
