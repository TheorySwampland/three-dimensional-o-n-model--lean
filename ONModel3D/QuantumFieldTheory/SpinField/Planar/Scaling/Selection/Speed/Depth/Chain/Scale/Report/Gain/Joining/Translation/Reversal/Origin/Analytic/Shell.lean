module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Image
import Mathlib.Tactic.Positivity

/-! Apply the measured shell estimate to the polynomial coordinates of a fixed real jet. All parameters except the geometric factor are chosen before its order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine (Covariant)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {n : ℕ} {F G : Frame κ} (b : Book κ)
    (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) {A R : ℝ}

local notation "U₀" => Network.Flow.Frame.unit
set_option maxHeartbeats 3600000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 1024

open Translation.Interior.Exterior (paddedPrice padded_pos point_bound margin margin_pos choose_level)
open Network.Flow.Room (Proper Avoids Enclosure)
open Scaling.Selection.Letter.Period.Magnetic.Insertion
variable {η : Wide} {T : Tuning κ} {v : Flow.Family} {q : Flow.Sphere} {y : Point 2}
    {C B c k H : ℝ}
    (Λ : Space J →ₗ[J] J) (D₁ : Matrix κ κ J)
    {Z : Flow.Family → J}
    {f : Fin (n+1) → Flow.Family → ℝ}

local notation "I₁" => Chain.field b Λ D D₁ K F
local notation "cost₁" => growth k C H ^ n * coefficientCost F G T η R B C A

omit [Fintype κ] in
theorem weight_eq (G : Frame κ) (η : Wide) (v : Flow.Family) (q : Flow.Sphere) :
    weightAt G η v q = paddedPrice G η v q := by
  rw [weightAt,paddedPrice,Slot.price,zero_mul,Real.exp_zero,mul_one]
  rfl

theorem shell_order (μ : Module.Dual ℝ J) (φ : Fin (n+1) → Module.Dual ℝ J)
    (hp : ∀ w z, μ (Z w * z) = ∑ j, f j w * φ j z)
    (hr : G.ratio.val = F.ratio.val) (hf : Fit F) (hc : 1 ≤ c)
    (hη : η.val ≤ 1/2) (hC : 1 ≤ C)
    (hZ' : ∀ j w, Transfer.amount c w * |f j w| ≤ C^(1+n) * load G.ratio.val G.cost η.val w)
    (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hfront : ∀ i j l (g : Flow.Sphere), g.1 = 0 → ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
      |φ l (K y (b.front J g i) * Book.entry D i j)| ≤
        frontRate F * (H^n * A) * g.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6)
    (hZ : b.Printed Λ D F Z) (he : F.ends = b.ends)
    (hplace : Slot.Placement F (1/3)) (hk : 0 ≤ k) (hb : 0 ≤ B)
    (hI : ∀ w z, Proper F w → Avoids F T w z →
      Transfer.amount c w * |μ (I₁ w z)| ≤ ((F.around T.fine w z).2.val^3)⁻¹ *
        (k^n * B * weightAt G η w (F.around T.fine w z)))
    (h₀ : ∀ w, Proper F w → w.1 = 0 → ∀ z, I₁ w z = 0)
    (hv : Enclosure F v q) (hq : q.1 = 0)
    (hy : margin F T R * q.2.val ≤ QFTInfra.Foundation.radius y) :
    Transfer.amount c v * |μ (I₁ v y)| ≤ (cost₁) *
      (paddedPrice G η v q * q.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6) := by
  have hC₀ := zero_le_one.trans hC
  have h₁ := mul_nonneg (pow_nonneg hh n) ha
  have h₂ := mul_nonneg (frontRate_nonneg F) h₁
  have ho := padded_pos G η v q
  have hd : 0 < q.2.val := q.2.property
  have ht : 0 ≤ paddedPrice G η v q * q.2.val^3 *
      (QFTInfra.Foundation.radius y)⁻¹^6 := mul_nonneg (mul_nonneg ho.le (pow_pos hd 3).le)
    (pow_nonneg (inv_nonneg.mpr (Current.Multiple.radius_nonneg y)) _)
  by_cases hn : v.1 = 0
  · rw [h₀ v hv.proper hn y,map_zero,abs_zero,mul_zero]
    have h₃ := coefficientCost_nonneg F G T η R hb hC₀ ha
    have h₄ : 0 ≤ growth k C H := hk.trans (le_max_left ..)
    exact mul_nonneg (mul_nonneg (pow_nonneg h₄ n) h₃) ht
  obtain ⟨l,hl⟩ := choose_level (T := T) (R := R) (q := q) (y := y) hf
    (by rwa [hq,sub_zero])
  have hi (w : Flow.Family) (z : Point 2) (hw : Proper F w) (hz : Avoids F T w z) :
      Transfer.amount c w * |μ (I₁ w z)| ≤ ((F.around T.fine w z).2.val^3)⁻¹ *
        (k^n * B * paddedPrice G η w (F.around T.fine w z)) := by
    rw [← weight_eq]
    exact hI w z hw hz
  have hp₁ := point_bound (φ := φ) (f := f) (Z := Z) (R := R)
    b D K μ hp hr hf hc hη (pow_nonneg hC₀ _) hZ' h₂
    hfront Λ D₁ hZ he hplace (mul_nonneg (pow_nonneg hk n) hb)
    hi hv hn hq hl
  exact hp₁.trans (mul_le_mul_of_nonneg_right (order_cost F G T η R hk hb hC₀ hh ha n) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
