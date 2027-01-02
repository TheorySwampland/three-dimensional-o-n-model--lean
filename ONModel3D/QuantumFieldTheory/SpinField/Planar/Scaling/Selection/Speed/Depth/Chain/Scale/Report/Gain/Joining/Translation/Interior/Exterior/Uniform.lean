module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Finite
import Mathlib.Tactic.Positivity

/-! Choose a common exterior radius and a price for the projected insertion. Both are independent of the graph, enclosure and source position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Joint.Density.Annulus (crown)
open Acceleration.Start.Transfer (amount)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J ι : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [Fintype ι]
    {F G : Frame κ} {W : Flow.Family → ℝ} {Z : Flow.Family → J}
    {c C : ℝ} {η : Wide} {w : Flow.Family} {q : Flow.Sphere} {n : ℕ}

set_option maxHeartbeats 1000000

open Network.Flow.Room (Proper Avoids Enclosure)
open Scaling.Selection.Letter.Period.Magnetic.Insertion

variable (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J)
    (K : Point 2 → Space J →ₗ[J] J) (μ : Module.Dual ℝ J)
    {f : ι → Flow.Family → ℝ} {φ : ι → Module.Dual ℝ J}
    {T : Tuning κ} {C₁ : ℝ}
local notation "I₀" => Chain.field b L D D₁ K F

def Decays (F G : Frame κ) (η : Wide) (c : ℝ) (I : Flow.Family → Point 2 → J)
    (μ : Module.Dual ℝ J) :=
  ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∀ {w : Flow.Family} {q : Flow.Sphere}, Enclosure F w q →
    q.1 = 0 → ∀ y : Point 2, R*q.2.val ≤ QFTInfra.Foundation.radius y →
      Acceleration.Start.Transfer.amount c w * |μ (I w y)| ≤
        B * (paddedPrice G η w q * q.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6)

set_option maxHeartbeats 1500000 in
theorem uniform_point
    (hp : ∀ x z, μ (Z x * z) = ∑ l, f l x * φ l z)
    (hr : G.ratio.val = F.ratio.val) (hf : Fit F) (hc : 1 ≤ c)
    (hη : η.val ≤ 1/2)
    (hW : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Acceleration.Start.Transfer.amount c x * |f l x| ≤
      C * load G.ratio.val G.cost η.val x)
    (hfront : ∀ l, ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ (i k : κ) (g : Flow.Sphere), g.1 = 0 →
      ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
      |φ l (K y (b.front J g i) * Book.entry D i k)| ≤ B*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6)
    (hZ : b.Printed L D F Z) (he : F.ends = b.ends)
    (hplace : Slot.Placement F (1/3)) (h₁ : 0 ≤ C₁)
    (hI : ∀ v z, Proper F v → Avoids F T v z →
      Acceleration.Start.Transfer.amount c v * |μ (I₀ v z)| ≤ ((F.around T.fine v z).2.val^3)⁻¹ *
        (C₁ * paddedPrice G η v (F.around T.fine v z)))
    (hv : ∀ v, Proper F v → v.1 = 0 → ∀ z, I₀ v z = 0) :
    Decays F G η c I₀ μ := by
  obtain ⟨C,hC,hf'⟩ := finite_word hW
  obtain ⟨R,B,_,hB,hf₀⟩ := finite_front hfront
  let A := lastCost F G T η C₁ R + packetCost ι F G η * (C*B) * (1-Real.exp (-(1/2:ℝ)))⁻¹
  have ha : 0 ≤ A := add_nonneg (lastCost_nonneg _ _ _ _ h₁ _)
    (mul_nonneg (mul_nonneg (packetCost_nonneg ..) (mul_nonneg hC hB))
      (inv_pos.mpr (sub_pos.mpr half_decay)).le)
  refine ⟨margin F T R,A,margin_pos ..,ha,fun {w q} hw hq y hy => ?_⟩
  by_cases hn : w.1 = 0
  · rw [hv w hw.proper hn y,map_zero,abs_zero,mul_zero]
    have hx := padded_pos G η w q
    have hd : 0 < q.2.val := q.2.property
    positivity
  obtain ⟨n,hy'⟩ := choose_level (T := T) (R := R) (q := q) (y := y) hf
    (by rwa [hq,sub_zero])
  exact point_bound b D K μ hp hr hf hc hη hC hf' hB hf₀ L D₁ hZ he hplace h₁ hI hw hn hq hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
