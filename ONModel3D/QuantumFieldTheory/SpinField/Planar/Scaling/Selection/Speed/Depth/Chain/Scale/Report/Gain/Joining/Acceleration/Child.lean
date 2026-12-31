module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Average
import Mathlib.Tactic.Positivity

/-! At the reference parameter all children translate the same
radial response. The triangular flag concerns the limiting packet
alone, without its finite-depth residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

structure Child (m : Panel h p H U) (I : Type) [Fintype I] (b K : ℝ) (k : ℕ) where
  count : (Fintype.card I : ℝ) = b^3
  move : I → E →L[ℝ] E
  price : ∀ i, ‖move i‖ ≤ K
  J : U →L[ℝ] E
  menu : ∀ y, m.Q (J y) = y
  base : ‖J‖ ≤ K
  flag : ℕ → Submodule ℝ U
  first : flag 0 = ⊤
  last : flag k = ⊥
  triangular : ∀ i, ∀ j < k, ∀ x ∈ flag j,
    x - m.Q (move i (packet m x)) ∈ flag (j+1)

def loss (K : ℝ) := 1 + ‖m.Q‖ * (K * ‖packet m‖)

def perturb (K C : ℝ) (n : ℕ) := ‖m.Q‖ * (K * error m C n)

theorem perturb_limit (K C : ℝ) : Tendsto (perturb m K C) atTop (𝓝 0) := by
  simpa only [mul_zero] using! ((error_limit m C).const_mul K).const_mul ‖m.Q‖

namespace Child

variable {m} {I : Type} [Fintype I] {b K C : ℝ} {k n : ℕ} {L : U ≃L[ℝ] U}
    (w : Child m I b K k)

def step (n : ℕ) : E →L[ℝ] E := ∑ i, (w.move i).comp (m.lift n)

def image (n : ℕ) (L : U ≃L[ℝ] U) (i : I) : U →L[ℝ] E :=
  (w.move i).comp (restored m n L)

theorem step_apply (n : ℕ) (x : E) : w.step n x = ∑ i, w.move i (m.lift n x) := by
  rw [step,_root_.sum_apply]
  rfl

theorem step_low [CompleteSpace H] (hm : ∀ x, m.i (L x) = (m.t^n) (m.i x)) (x : U) :
    w.step n (m.S x) = ∑ i, w.image n L i (L x) := by
  rw [step_apply,restored_exact m hm]
  rfl

theorem move_le (i : I) (x : E) : ‖w.move i x‖ ≤ K * ‖x‖ :=
  (w.move i).le_of_opNorm_le (w.price i) x

theorem packet_le (i : I) (x : U) :
    ‖x-m.Q (w.move i (packet m x))‖ ≤ loss m K * ‖x‖ := by
  have hK := (norm_nonneg _).trans (w.price i)
  rw [loss,add_mul,one_mul,mul_assoc,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((m.Q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((w.move_le i _).trans
      (mul_le_mul_of_nonneg_left ((packet m).le_opNorm _) hK)) (norm_nonneg _))))

theorem image_le (hK : 0 ≤ K) (hL : ∀ x, ‖L.symm x‖ ≤ C*(m.α * (m.a*γ))^n * ‖x‖)
    (he : error m C n ≤ 1) (i : I) :
    ‖w.image n L i‖ ≤ K * (1 + ‖packet m‖) := by
  refine (w.image n L i).opNorm_le_bound (by positivity) fun x => ?_
  rw [mul_assoc,add_mul,one_mul]
  refine (w.move_le i _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hu := (restored_offset m hL x).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  exact (norm_le_norm_sub_add _ (packet m x)).trans (add_le_add hu ((packet m).le_opNorm _))

theorem project_le (hK : 0 ≤ K) (hL : ∀ x, ‖L.symm x‖ ≤ C*(m.α * (m.a*γ))^n * ‖x‖)
    (i : I) (x : U) :
    ‖m.Q (w.move i (packet m x)) - m.Q (w.image n L i x)‖ ≤ perturb m K C n * ‖x‖ := by
  rw [norm_sub_rev,image,ContinuousLinearMap.comp_apply,← map_sub,← map_sub,
    perturb,mul_assoc,mul_assoc]
  exact (m.Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((w.move_le i _).trans
    (mul_le_mul_of_nonneg_left (restored_offset m hL x) hK)) (norm_nonneg _))

end Child

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
