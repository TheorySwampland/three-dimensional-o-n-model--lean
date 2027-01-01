module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Value

/-! Clearance covers every leg and every labelled wall in the native
ordering. The fixed-order expression recovers the actual reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Magnetic
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
namespace Graph

variable {g : Graph} {A B d : ℝ} {z w : Atlas.Space}
local notation "P₀" => kinds g.word

theorem placed_leg {J : Type} [CommRing J] (hz : ‖z‖ = 1)
    (ht : g.Clearance (d/2) B z) (hc : g.Clearance (d/2) B w)
    (hi : g.Internal d B) (hd : 32 ≤ d) (hb : 1 ≤ B)
    (i : Diagram.Leg (form (P₀))) :
    Carries z w (token J ((draw (P₀) (g.place z).2).1 i))
      (token J ((draw (P₀) (g.place w).2).1 i)) := by
  let j := pick (Network.Flow.single (P₀)) i
  have he (a : Atlas.Space) :
      (draw (P₀) (g.place a).2).1 i = leg (g.pole j) a (g.word.2 j).pin := by
    change (item (g.pole j) a (g.word.2 j)).pin = _
    cases g.word.2 j <;> rfl
  have hm : QFTInfra.Foundation.radius ((g.word.2 j).pin.1 - (g.word.2 j).center) ≤ 4 * (g.word.2 j).last B := by
    have hh : (g.word.2 j).pin.1 = (g.word.2 j).center := by cases g.word.2 j <;> rfl
    rw [hh,sub_self,Mobius.Table.radius_zero]
    exact mul_nonneg (by norm_num) (Item.last_pos hb _).le
  rw [he,he]
  exact Carries.leg (g.unit j) hz (ht.allows hi hd hb j _ hm) (hc.allows hi hd hb j _ hm)

theorem placed_wall {R : Spacing} (ht : g.Clearance (d/2) R.val z)
    (hi : g.Internal d R.val) (hd : 32 ≤ d) (hb : 1 ≤ R.val)
    (i : Diagram.Chain (form (P₀))) :
    usable (g.pole (pick (chained (P₀)) i)) z ((draw (P₀) g.word.2).2 i)
      R ((form (P₀)).2.2 i) := by
  have h := ht.allows hi hd hb (owner (P₀) (Diagram.first (.inr i : Diagram.Branch (form (P₀)))))
  unfold Allows at h
  rw [← by_index g.word rfl (.inr i)] at h
  exact h

open Critical.Interaction (Kernel)

theorem as_fixed {κ : Type} [Fintype κ] (g : Graph) (z : Atlas.Space) (b : Book κ)
    (D : Module.End ℝ (κ → ℝ)) (F : Frame κ) (K : Kernel 2) (δ : ℝ) :
    g.value z b (Grade.law K δ) D F =
      Borel.fixed b D F K δ (kinds g.word) g.word.2 (g.place z).2 g.pole z := by
  change Borel.fixed b D F K δ (kinds (g.place z)) g.word.2 (g.place z).2 g.pole z = _
  rw [g.same_kinds]
  rfl

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
