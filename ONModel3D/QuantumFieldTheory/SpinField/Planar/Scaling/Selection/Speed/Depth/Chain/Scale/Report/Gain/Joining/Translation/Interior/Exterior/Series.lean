module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every projected low component is charged at its own radius. Multiplication by the gain of its enclosing chain makes the complete sum uniformly convergent. -/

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
    {c C : ℝ} {η : Wide} {q : Flow.Sphere} {n : ℕ}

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
    {T : Tuning κ} {y : Point 2} (w : Flow.Family)

local notation "ρ₀" => Real.exp (-(1/2 : ℝ))
local notation "part₀" => fun j => ∑ i, K y (b.front J (sphere F.ratio q j) i) *
  D (crown F Z (w,q) j) i
local notation "bill₀" => packetCost ι F G η * (C * B)
local notation "rate₀" => paddedPrice G η w q * (Subtype.val (Prod.snd q))^3 * (QFTInfra.Foundation.radius y)⁻¹^6

include hp hr hf hc hη hC hf' hfront

theorem shell_bound (hq : q.1 = 0) (hy : Level F T R q y n)
    (j : ℕ) (hj : j < n) :
    Acceleration.Start.Transfer.amount c w * |μ (part₀ j)| ≤ bill₀ * rate₀ * ρ₀^j := by
  have h := pair_bound μ hp hr hf hc hη hC hf' w q j D
    (fun i => K y (b.front J (sphere F.ratio q j) i))
    (fun i k l => hfront i k l (sphere F.ratio q j) hq y (hy.template hq j hj))
  refine h.trans_eq ?_
  have he : layerRate F.ratio.val ^ j * (sphere F.ratio q j).2.val^3 =
      q.2.val^3 * ρ₀^j := layer_cancel F.ratio.property _ _
  calc
    _ = packetCost ι F G η * (C*B) * paddedPrice G η w q * (QFTInfra.Foundation.radius y)⁻¹^6 *
        (layerRate F.ratio.val ^ j * (sphere F.ratio q j).2.val^3) := by ring
    _ = _ := by rw [he]; ring

include hB in
theorem shells_bound (hq : q.1 = 0) (hy : Level F T R q y n) :
    Acceleration.Start.Transfer.amount c w * |μ (∑ j ∈ range n, part₀ j)| ≤ bill₀ * (1-ρ₀)⁻¹ * rate₀ := by
  have ha : 0 ≤ Acceleration.Start.Transfer.amount c w := (pow_pos (zero_lt_one.trans_le hc) _).le
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ha).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun j hj =>
    shell_bound b D K μ hp hr hf hc hη hC hf' hfront w hq hy j (mem_range.mp hj))).trans ?_
  have ht := packetCost_nonneg ι F G η
  have hx := padded_pos G η w q
  have hd : 0 < q.2.val := q.2.property
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (layer_sum n) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
