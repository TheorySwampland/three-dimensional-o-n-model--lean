module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic

/-! Only negative labels carry weights. Each remote label contributes
one reciprocal factor, while a local insertion has its own weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open QFTInfra.Foundation
open Collision.Ring (factor)
open List (replicate)

variable {I : Type} [DecidableEq I] {ν : State} {z : UnitFn} {Δ : ℝ}

theorem ranked_result (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (x : I → Point 2) (p : I) {t R : ℝ} {v : Point 2} (ht : 0 ≤ t) (hr : 0 < R)
    (he : ∀ i, x i ≠ remote R) (hv : ∀ i, x i ≠ v) :
    Stable.Result (ranked ν z Δ R t x p v) := by
  have hd (i j : I) : x i ≠ if j = p then remote R else v := by
    split
    · exact he i
    · exact hv i
  refine (Cloud.joint_result h hg x _ hd).scale _ _ (fun _ => zero_le_one) ?_
  intro j
  change 0 ≤ if j = p then (factor Δ R)⁻¹ else t
  split
  · exact (inv_pos.mpr (Ring.factor_pos Δ hr)).le
  · exact ht

theorem ranked_remote (ν : State) (z : UnitFn) (Δ R t : ℝ) (x : I → Point 2)
    (p : I) (v : Point 2) (P : List I) (k : ℕ) :
    ranked ν z Δ R t x p v P (replicate k p) =
      ((Cloud.joint ν z (P.map x) (replicate k (remote R)) / factor Δ R ^ k : ℝ) : ℂ) := by
  simp [ranked, Stable.scaled, List.map_const', List.prod_replicate, div_eq_mul_inv, mul_comm]

theorem ranked_local (ν : State) (z : UnitFn) (Δ R t : ℝ) (x : I → Point 2)
    (p : I) (v : Point 2) (P : List I) (k : ℕ) {l : I} (hl : l ≠ p) :
    ranked ν z Δ R t x p v P (l :: replicate k p) =
      ((t * Cloud.joint ν z (P.map x) (v :: replicate k (remote R)) / factor Δ R ^ k : ℝ) :
        ℂ) := by
  simp [ranked, Stable.scaled, List.map_const', List.prod_replicate, hl, div_eq_mul_inv,
    mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
