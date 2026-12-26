module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! A negative shell tests the first variation of the four-leg
deficit. Both the constant and linear terms have multiplicity two,
halving the error from the sixteen assignments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Filter NonGaussian QFTInfra.Foundation
open Replica
open Replica.Free (Dose)
open Collision.Ring (Stack Zone factor)
open Cloud (Stage fine spot atom)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ C M t u α : ℝ} {y v : Point 2}

theorem test_variation (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (X V Y : Dose) (D : Zone) (t : ℝ) :
    test X V Y (fun P N => Stack.empty.read ν z n P N +
      -t * D.sum n (Stack.empty.mark ν z n P N)) =
      2 * (deficit ν z n X X V Y - t * D.sum n (fun w => gain ν z n X V Y (atom w))) := by
  rw [test_linear X V Y (Stack.empty.read ν z n)
    (fun P N => D.sum n (Stack.empty.mark ν z n P N)) (-t), test_empty hν,
    test_sum X V Y D n (Stack.empty.mark ν z n)]
  simp only [test_mark hν, Zone.sum_const_mul]
  ring

private theorem half_error {a c t g E : ℝ} (ha : 0 ≤ a)
    (he : |a - 2 * (c - t * g)| ≤ 16 * E) : t * g ≤ c + 8 * E := by
  linarith only [ha, (le_abs_self _).trans he]

theorem Setting.upper_at (hS : Setting y v u α) (h : Ring.Control ν z Γ)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Ring.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) {L : Filter Stage}
    (hl : L ≤ fine) (hn : Tendsto Prod.snd L Γ.net) :
    ∀ᶠ a : Stage in L,
      t * (patchAt Γ v u α).sum a.2
        (fun w => gain ν z a.2 (spot 0 a) (spot v a) (spot y a) (atom w)) ≤
      deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (spot y a) +
        8 * (Layer.penalty 2 1 * (M*t)^2 * (32^4 * Γ.rate (α*u) * Γ.rate 1)) := by
  filter_upwards [hS.step_at h hC hr hc ht hsmall hl hn] with a hs
  let D := patchAt Γ v u α
  let S := Stack.empty.push (α*u) D (-t)
  have hx : Cloud.Prob (spot 0 a) := Cloud.cube_prob ..
  have hv : Cloud.Prob (spot v a) := Cloud.cube_prob ..
  have hy : Cloud.Prob (spot y a) := Cloud.cube_prob ..
  have he := test_error hx hv hy (F := S.read ν z a.2)
    (G := fun P N => Stack.empty.read ν z a.2 P N +
      -t * D.sum a.2 (Stack.empty.mark ν z a.2 P N)) hs
  rw [test_variation h.free] at he
  exact half_error (test_nonneg S h.free z a.2 hx.1 hv.1 hy.1) he

theorem Setting.upper (hS : Setting y v u α) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Ring.Capacity ν z Δ 256 M)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) :
    ∀ᶠ a : Stage in fine,
      t * (patch Δ v u α).sum a.2
        (fun w => gain ν z a.2 (spot 0 a) (spot v a) (spot y a) (atom w)) ≤
      deficit ν z a.2 (spot 0 a) (spot 0 a) (spot v a) (spot y a) +
        8 * (Layer.penalty 2 1 * (M*t)^2 * (32^4 * factor Δ (α*u))) := by
  have hone : (Ring.homogeneous Δ).rate 1 = 1 := Real.one_rpow _
  simpa only [hone,mul_one] using! hS.upper_at (h.control hg) le_rfl
    (Ring.Gauge.Comparable.mono (h.comparable hS.mul_pos) (by norm_num)) hc.general ht hsmall le_rfl Cloud.mesh_limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
