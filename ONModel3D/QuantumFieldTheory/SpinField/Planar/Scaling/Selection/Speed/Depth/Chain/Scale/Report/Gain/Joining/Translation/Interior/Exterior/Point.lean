module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true last shell and all earlier low components give a common inverse sixth-power estimate on the original marked observation. -/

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
variable (b : Book κ) (D : Module.End J (κ → J)) (K : Point 2 → Space J →ₗ[J] J)
    (μ : Module.Dual ℝ J) {f : ι → Flow.Family → ℝ} {φ : ι → Module.Dual ℝ J}
    (hp : ∀ x z, μ (Z x * z) = ∑ l, f l x * φ l z)
    (hr : G.ratio.val = F.ratio.val) (hf : Fit F) (hc : 1 ≤ c)
    (hη : η.val ≤ 1/2) (hC : 0 ≤ C)
    (hf' : ∀ l x, Acceleration.Start.Transfer.amount c x * |f l x| ≤ C * load G.ratio.val G.cost η.val x)
    {B R : ℝ} (hB : 0 ≤ B)
    (hfront : ∀ i k l (g : Flow.Sphere), g.1 = 0 → ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
      |φ l (K y (b.front J g i) * Book.entry D i k)| ≤ B*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6)
    {T : Tuning κ} {y : Point 2}

local notation "ρ₀" => Real.exp (-(1/2 : ℝ))
local notation "part₀" => fun j => ∑ i, K y (b.front J (sphere F.ratio q j) i) *
  D (crown F Z (w,q) j) i
local notation "bill₀" => packetCost ι F G η * (C * B)
local notation "rate₀" => paddedPrice G η w q * (Subtype.val (Prod.snd q))^3 * (QFTInfra.Foundation.radius y)⁻¹^6

open Scaling.Selection.Letter.Period.Magnetic.Insertion
open Network.Flow.Room (Proper Avoids Enclosure)
variable (L : Space J →ₗ[J] J) (D₁ : Matrix κ κ J)
    (hZ : b.Printed L D F Z) (he : F.ends = b.ends)
    (hplace : Slot.Placement F (1/3)) {C₁ : ℝ} (h₁ : 0 ≤ C₁)
local notation "I₀" => Chain.field b L D D₁ K F
local notation "W₀" => Network.Flow.Frame.wrap ((w,q),n)

local notation "cost₀" => lastCost F G T η C₁ R + bill₀ * (1-ρ₀)⁻¹

include hp hr hf hc hη hC hf' hB hfront hZ he hplace h₁

theorem point_bound
    (hI : ∀ v z, Proper F v → Avoids F T v z →
      Acceleration.Start.Transfer.amount c v * |μ (I₀ v z)| ≤ ((F.around T.fine v z).2.val^3)⁻¹ *
        (C₁ * paddedPrice G η v (F.around T.fine v z)))
    (hw : Enclosure F w q) (hne : w.1 ≠ 0) (hq : q.1 = 0) (hy : Level F T R q y n) :
    Acceleration.Start.Transfer.amount c w * |μ (I₀ w y)| ≤ (cost₀) * rate₀ := by
  have ht : 0 ≤ Acceleration.Start.Transfer.amount c w := (pow_pos (zero_lt_one.trans_le hc) _).le
  have hz := renew b L D D₁ K hf hZ he hplace hw hy.miss hy.misses
  rw [hz,map_add,add_mul (lastCost ..)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add (wrapped_bound μ hr hf hc hη h₁ hI hw hne hq hy)
    (shells_bound b D K μ hp hr hf hc hη hC hf' hB hfront w hq hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
