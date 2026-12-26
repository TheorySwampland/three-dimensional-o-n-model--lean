module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Left
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Right
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! For the exchange on the six remaining legs, each Wick pairing
uses one far and one near propagator. The other two terms keep the
respective narrow pair intact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Quad (d d_symm)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {P Q T U : Pair} {H C s t R : ℝ}

theorem Clear.gap (hc : Clear t T U) {u i : Point 2} (hu : u ∈ ends T) (hi : i ∈ ends U) :
    t ≤ d u i := by
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hu hi
  rcases hu with rfl | rfl <;> rcases hi with rfl | rfl
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2

private theorem near_far (h : Quad.Data ν S z μ Δ α) (hs : 0 < s) (hr : s ≤ R)
    {x i y u : Point 2} (hxy : R ≤ d x y) (hiy : R ≤ d i y)
    (hxu : s ≤ d x u) (hiu : s ≤ d i u) :
    Quad.F ν z x i y u ≤ cap Δ R * cap Δ s := by
  have hc : Clear s (x,i) (y,u) := ⟨hr.trans hxy,hxu,hr.trans hiy,hiu⟩
  have hd : 0 < Δ := by linarith only [h.lower]
  have hR := hs.trans_le hr
  have ha := green_pos Δ hs
  have hb := green_pos Δ hR
  have he := hc.cross hs
  have hp := mul_le_mul (power_le hd hR hxy) (power_le hd hs hiu)
    (powerKernel_pos Δ he.2.2.2).le hb.le
  have hq := mul_le_mul (power_le hd hs hxu) (power_le hd hR hiy)
    (powerKernel_pos Δ he.2.2.1).le ha.le
  refine (Quad.wick h he).trans ((add_le_add hp hq).trans ?_)
  unfold cap
  linarith only [mul_pos hb ha]

theorem returning (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) (hc : Clear t T U)
    {u i : Point 2} (hu : u ∈ ends T) (hi : i ∈ ends U) :
    Gram.ReturnCost (padded ν z) P Q i u (cap Δ s) (cap Δ R)
      (left Δ α C s P) (right Δ α C H t R Q) := by
  have hr := hz.order.trans hz.last
  have hi' := hz.far i (List.mem_append_right (ends T) hi)
  refine ⟨?_,?_,?_⟩
  · exact near_far h hz.pos hr hz.cross.1 (hi'.1.trans_eq (d_symm Q.1 i))
      (hz.near u hu).1 (hz.order.trans (hc.swap.gap hi hu))
  · change cap Δ s * Quad.F ν z P.1 P.2 Q.1 u ≤ _
    rw [Quad.comm_right]
    exact (left_mixed h hb hz hu hr hz.cross.1).le
  · have hq : Clear R Q (P.1,i) := ⟨hz.cross.swap.1,hi'.1,hz.cross.swap.2.2.1,hi'.2⟩
    change Quad.F ν z P.1 i Q.1 Q.2 ≤ _
    rw [Quad.swap h (hq.swap.cross hz.remote)]
    exact (right_mixed h hb hz hq (hz.anchor_le hi)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
