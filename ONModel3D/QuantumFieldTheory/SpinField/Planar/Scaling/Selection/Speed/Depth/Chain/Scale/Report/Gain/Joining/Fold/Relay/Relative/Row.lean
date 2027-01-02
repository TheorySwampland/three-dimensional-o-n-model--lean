module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Sum the exterior replacement against the input prediction and retain the same observed menus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open TreeJet.Replace (word_bounded localize)
open Meet.Marker (word)
open Layout (Readout level wall)
open Restore (Resolved observation template)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n i L l k : ℕ} {p : Site} {R ρ r : Spacing} {ε D η H C c : ℝ}
    {A κ : Type} [Fintype A] {K : Channel (width m) A}
    {P : Sensor A 0 L} {b : Book κ} {F : Flow.Frame κ}
    {g : Readout A ℝ m N j ρ} {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}
    (d : Resolved hν h hi P g D η)
    (f : Readout A Direction m N j ρ)
    (hb : ∀ s, (b.scheme s).Bounded l H)

local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p

include d hb in
theorem shell (he : 0 ≤ η) (hc : CutPrice C) (hC : 0 < C)
    (z : κ) (X : Observable) (hx : IsBoundedObservable X) (hs : DependsOn X (box M : Set Site)) :
    |∫ σ, ((Short.outer hν R b.unit b.base b.right M z).val -
      (h.outside hi f g z).reading P α) σ * X σ ∂ν.toMeasure| ≤
        TreeJet.Replace.loss l H (C*C) (max 1 (C*D)) * η * prediction X M := by
  obtain ⟨hl,hv⟩ := Layout.length_rear hb z
  rw [Restore.outer_eq hν R b]
  have ha : (h.outside hi f g z).reading P α =
      ∑ w : (b.outer z).support, (b.outer z w.val * (w.val.val.scale b.base)⁻¹) •
        observation (h.rear hi z w) P g := rfl
  rw [ha]
  have hm := le_max_left 1 (C*D)
  have hp := prediction_nonneg X M
  refine le_trans (TreeJet.Replace.signed_outer
    (fun w => word_bounded (fun t _ => (d.rear z w).original.local_bounded _ t))
    (fun w => (h.rear hi z w).read.shifted_bounded P α _) hv
    (show 0 ≤ (l:ℝ)*(C*(C*η*(max 1 (C*D))^l))*prediction X M by positivity) hx ?_) (le_of_eq ?_)
  · intro w
    rw [Restore.observation_eq _ P T]
    exact outside_price (d.rear z w) hν he hC hc (d.outside z w) hx hs
      ((Fintype.card_fin _).trans_le (hl w))
  unfold TreeJet.Replace.loss
  ring

include d hb in
theorem recovered (hD : 1 ≤ D) (he : 0 ≤ η) (hc : TreeJet.Replace.Cost C) (hC : 0 < C)
    (ht : CutPrice c) (h' : 0 < c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hi' : TreeJet.Replace.loss l H C D * η ≤ δ)
    (ho' : TreeJet.Replace.loss l H (c*c) (max 1 (c*D)) * η ≤ δ) :
    Accuracy ν P α (Short.inner hν R b.unit b.base b.left M)
      (Short.outer hν R b.unit b.base b.right M) (h.inside hi f g) (h.outside hi f g) δ :=
  ⟨hδ,fun z _ hk => (core d f hb hD he hc hC z hk).trans hi',fun z X hx hs =>
    (shell d f hb he ht h' z X hx hs).trans
      (mul_le_mul_of_nonneg_right ho' (prediction_nonneg ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
