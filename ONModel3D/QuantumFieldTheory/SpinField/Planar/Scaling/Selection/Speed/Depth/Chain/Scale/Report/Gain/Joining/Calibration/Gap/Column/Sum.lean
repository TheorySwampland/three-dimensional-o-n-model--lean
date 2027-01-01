module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Shift

/-! The translated letter monomial and the tail are two disjoint
lists of sites in the original table. Sum them before compressing the
sites of the menu. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column

open Network Network.Flow Finset Function
open Slot (Room scale Mass)
open Letter.Period.Magnetic
open Report (tile zone center site site_mem Step Active Mode vacuum)
open Packing (Grid)
open Recovery.Letter (Word)
open Acceleration.Menu (Signal Fits picked)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Physical (Block)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u t γ σ Δ : ℝ}
    {η : Wide} {m M N a q w n j : ℕ} {p : Flow.Pattern}
    (S : Step F u Δ σ m A Θ) (s : Active m S.r) (k : Fin s.val.card)
    (B : Bands F m M N u) (hu : 1/3 ≤ u) (he : S.r + (tile F m M).val*u ≤ u)
    (v : Fin s.val.card → Mode A)

local notation "Y" => fan S B hu he s v k
local notation "r" => Subtype.val (scale F w)
local notation "I" => { i // i ∈ zone m t }
local notation "E" => Mass F u

theorem sum (b : Block F m u t) (h : Room F u η γ)
    (hr : 0 ≤ S.r) (ht : t < 1/2) (hq : (width q:ℝ)/width m ≤ t-S.r)
    (ha : a ≤ M) (hy : Local.Tile F.ratio.val q a w) (hn : n ≤ a)
    (c : Fits F u r q j n p) (d : Signal A F u Δ σ) (z : A)
    (U : A → E) (hU : ∑ x, U x = vacuum F u η)
    (L : E →L[ℝ] ℝ) (hL : Initial.Tested L) (hp : Fan.Permutes η L) :
    ∑ x, Array.extend (zone m t) z (Array.row (b.test η h.fit.one L) (fun _ => U)) x *
      (tail S.mark v k (fan S B hu he s v k).bin a x *
        d.weight r q j n 0 (a-n) p (translate (site s.val k) q x)) =
      L (((fan S B hu he s v k).raw ha).product η h.fit.one h.upper (update (Release.raw S s v U) k
        ((spread h c (a-n)).product η h.fit.one h.upper
          (fun i => Array.mix U (d.scalar j n 0 (a-n) (p.color i)))) ∘ (fan S B hu he s v k).index ((fan S B hu he s v k).future a))) := by
  have hm : S.r ≤ t := sub_nonneg.mp
    ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hq)
  let f := carry S s k B hu he v (a := a) hm
  let g : Fin p.size → I := fun i => shifted S s k hr ht hq
    (picked r (scale F j).val q (p.point i))
  have hf : Injective f := carry_injective S s k B hu he v hm
  have hg : Injective g := (shifted_injective S s k hr ht hq).comp
    (c.injective (fan S B hu he s v k).pos)
  have hd : ∀ i j, f i ≠ g j := fun i _ =>
    separate S s k hr ht hq B hu he v hm ha hy i _
  have hh := position h Y ha (site s.val k) hy hn rfl c f g (fun _ => rfl) (fun _ => rfl)
  have hP := Physical.paired (hA := h.fit.one) (hu := h.upper) b _ _ _ hh hf hg hd hL hp
  let t₁ := fun i : ↥((fan S B hu he s v k).future a) => fun x => Report.read S.mark x (v i.val)
  let t₂ := fun i => d.scalar j n 0 (a-n) (p.color i)
  have ht' := Array.coupled _ z _ U hP hf hg hd hU t₁ t₂
  have hl (x : Word A m) :
      tail S.mark v k (fan S B hu he s v k).bin a x * d.weight r q j n 0 (a-n) p (translate (site s.val k) q x) =
        (∏ i, t₁ i (x (f i).val)) * ∏ i, t₂ i (x (g i).val) := by
    rw [tail_carry S s k B hu he v hm ha,Signal.weight]
    simp_rw [translate_shift S s k hr ht hq]
    rfl
  simp_rw [hl]
  refine ht'.trans ?_
  change L (((fan S B hu he s v k).raw ha).product η h.fit.one h.upper
    (Array.assemble (Array.split ((fan S B hu he s v k).not_future a))
      (fun i => Release.raw S s v U i.val) _)) = _
  rw [Array.assemble_split]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column
end
