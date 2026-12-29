module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coupled Gram test for strong convergence of the whole-plane
prediction. Approximate the limiting prediction on the other side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F G Z H : ℕ → Ξ → ℝ} {f g z h : Ξ → ℝ}

theorem pairing (hF : Square ρ F f) (hG : Square ρ G g) :
    Tendsto (fun n => ∫ x, F n x * G n x ∂ρ) atTop (𝓝 (∫ x, f x * g x ∂ρ)) := by
  simpa only [Measure.restrict_univ, Pi.mul_apply] using
    Separation.Boundary.integral_pair hF hG Set.univ

theorem difference (hz : MemLp z 2 ρ) (hh : MemLp h 2 ρ) :
    (∫ x, (z x - h x)^2 ∂ρ) =
      (∫ x, (z x)^2 ∂ρ) - 2 * (∫ x, z x * h x ∂ρ) + ∫ x, h x ^ 2 ∂ρ := by
  have hi : Integrable (fun x => 2 * (z x * h x)) ρ := (hz.integrable_mul hh).const_mul _
  rw [← integral_const_mul, ← integral_sub' hz.integrable_sq hi,
    ← integral_add (hz.integrable_sq.sub hi) hh.integrable_sq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

theorem error_limit (hz : MemLp z 2 ρ) (hZ : ∀ n, MemLp (Z n) 2 ρ)
    (hH : Square ρ H h)
    (hs : Tendsto (fun n => ∫ x, Z n x ^ 2 ∂ρ) atTop (𝓝 (∫ x, z x ^ 2 ∂ρ)))
    (hp : Tendsto (fun n => ∫ x, Z n x * H n x ∂ρ) atTop (𝓝 (∫ x, z x * h x ∂ρ))) :
    Tendsto (fun n => ∫ x, (Z n x - H n x)^2 ∂ρ) atTop (𝓝 (∫ x, (z x - h x)^2 ∂ρ)) := by
  rw [difference hz hH.fixed]
  refine ((hs.sub (hp.const_mul 2)).add ?_).congr fun n =>
    (difference (hZ n) (hH.varying n)).symm
  simpa only [sq] using pairing hH hH

/-- Reflected testing gives the second moment. Only a dense family
from the opposite half-space has to witness the mixed moment. -/
theorem gram (hz : MemLp z 2 ρ) (hZ : ∀ n, MemLp (Z n) 2 ρ)
    (hs : Tendsto (fun n => ∫ x, Z n x ^ 2 ∂ρ) atTop (𝓝 (∫ x, z x ^ 2 ∂ρ)))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ (H : ℕ → Ξ → ℝ) (h : Ξ → ℝ), Square ρ H h ∧
      (∫ x, (z x - h x)^2 ∂ρ) < ε ∧
      Tendsto (fun n => ∫ x, Z n x * H n x ∂ρ) atTop (𝓝 (∫ x, z x * h x ∂ρ))) :
    Square ρ Z z := by
  refine ⟨hz,hZ,tendsto_order.mpr ⟨fun a ha => .of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩⟩
  intro b hb
  obtain ⟨H,h,hH,hh,hp⟩ := hd (b/10) (by positivity)
  filter_upwards [(error_limit hz hZ hH hs hp).eventually_lt_const hh,
    hH.limit.eventually_lt_const (by positivity : (0:ℝ) < b/10)] with n h₁ h₂
  have h₃ := Strong.Coupling.chain (hZ n) (hH.varying n) hH.fixed hz
  simp_rw [sub_sq_comm (h _)] at h₃
  linarith only [h₃, h₁, h₂, hh, hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
