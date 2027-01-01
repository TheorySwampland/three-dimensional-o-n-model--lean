module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual block at the perturbed parameter has a distributed
right inverse in the same low coordinates for every choice of source
center. The smallness estimate treats all children together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas Reference.Locality

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

variable {b n l : ℕ} {μ c K k τ a : ℝ} {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p}

def placement {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p} (p : Choice b c k) (h : Panel X l v L c K)
    (hb : (b:ℝ) = B^l) (hc : 0 < c) (hK : 1 ≤ K) (hμ : 24 ≤ μ) :
    Projection.Placement (readAt X n)
      ((route X n b μ l v).comp (supplyAt X (n*b))) (ContinuousLinearMap.id ℝ _) p K := by
  refine ⟨fun _ => X.m.Q,fun y i => moved X l v L (shift μ y (y.child i)),L,
    (ContinuousLinearMap.norm_id_le).trans hK,fun _ _ => rfl,?_,fun _ _ => h.norm _,?_,?_⟩
  · intro x
    exact funext fun y => Band.split X (v := v) (L := L) (μ := μ) p x y h
  · intro y i hi
    exact (h.near _ ((close hμ y i hc.le hi).trans (by linarith))).trans (by norm_num)
  intro x
  rw [hb]
  exact (h.back x).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (pow_nonneg (pow_nonneg X.F.ratio.property.le l) 3) hK) (norm_nonneg _))

theorem back (p : Choice b c k) (h : Panel X l v L c K) (hb : (b:ℝ) = B^l)
    (hc : 0 < c) (hk : 0 < k) (hK : 1 ≤ K) (hμ : 24 ≤ μ)
    (ha : 0 < a) (hτ : 0 ≤ τ) (ht : τ ≤ log 2) (hx : c/n ≤ a) :
    Nonempty (Back (readAt X n) ((route X n b μ l v).comp (supplyAt X (n*b)))
      (Projection.rate (n*b) τ a) (Projection.rate n τ a)
      (fun z => Reference.Locality.weight (Projection.rate n τ a z)) (4*(Projection.budget K k)^2)) :=
  (placement X p h hb hc hK hμ).back hk hK ha hτ ht hx _ fun _ _ => rfl

theorem high (h : Panel X l v L c K) (hb : (b:ℝ) = B^l) (hK : 1 ≤ K)
    {σ : ℝ} (hd : 6*σ ≤ d-3)
    (x : Cell (n*b) → E) (hx : readAt X (n*b) x = 0) :
    ‖route X n b μ l v x‖ ≤ K * (((b:ℝ)^(-σ))^2)^3 * ‖x‖ := by
  have h₀ := zero_lt_one.trans_le hK
  have hu : 1 ≤ (b:ℝ) := by rw [hb]; exact one_le_pow₀ X.large.le
  refine (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ K * (((b:ℝ)^(-σ))^2)^3 * ‖x‖)).mpr fun y => ?_
  rw [route_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun _ => K * (b:ℝ)^(-d) * ‖x‖) fun i _ => ?_).trans ?_)
  · have he : X.m.Q (x (y.child i)) = 0 := congrFun hx _
    rw [hb]
    exact (h.high _ _ he).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x _)
      (mul_nonneg h₀.le (Real.rpow_nonneg (pow_nonneg X.F.ratio.property.le l) _)))
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hs : (Fintype.card (Cell.Digit b):ℝ) = (b:ℝ)^3 := by simp [Cell.Digit]
  rw [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (high_rate hu hd) h₀.le) (norm_nonneg _))
  exact le_of_eq (by ring)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
