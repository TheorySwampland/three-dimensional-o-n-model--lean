module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Formula.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable

/-! The unmarked copy has equal counts of the two signs. The other
copy must therefore have one more remote leg, for any location of the
moving positive site. The identity holds before taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open NonGaussian QFTInfra.Foundation
open Cloud (Stage spot points table atom value)
open Collision.Ring (factor)
open List (replicate)

variable {ν : State} {z : UnitFn} {R : ℝ}

private theorem replicate_zero (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (a : Stage) (x y : Point 2) (i j : ℕ) (hne : i ≠ j) :
    (table ν z a.2 (replicate i (spot x a)) (replicate j (spot y a))).re = 0 := by
  have h := Cloud.table_result hν z a.2 (fun p => spot p a) (fun p => spot p a)
    (fun _ => (Cloud.cube_prob ..).1) (fun _ => (Cloud.cube_prob ..).1)
  have he := h.symmetric.neutral (replicate i x) (replicate j y) (by simpa using hne)
  simp only [List.map_replicate] at he
  rw [he, Complex.zero_re]

@[expose] noncomputable def trialAt (ν : State) (z : UnitFn) (Γ : Ring.Gauge)
    (k : ℕ) (R : ℝ) (p : Stage → Site) (a : Stage) :=
  Odd.averageSingleAt Ring.Stack.empty ν z a.2 Γ (R/2)
    (points (replicate k tip) a) (points (replicate (k+1) (remote R)) a) (p a)

theorem trial_eq_at (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (Γ : Ring.Gauge)
    (k : ℕ) (hR : 0 < R) (p : Stage → Site) (a : Stage) :
    trialAt ν z Γ k R p a = normalRatio Γ R k * sum 0
      (fun j => value ν z (fun b => atom (p b) :: points (replicate j tip) b)
        (points (replicate (j+1) (remote R))) a / Γ.radial R ^ (j+1))
      (fun j => value ν z (points (replicate j tip)) (points (replicate j (remote R))) a /
        Γ.radial R ^ j) k := by
  rw [trialAt, Odd.averageSingle_empty_at hν, Odd.raw]
  simp only [points, List.map_replicate, List.length_replicate, Odd.normalAt]
  rw [Odd.blend_replicate, Odd.repeated_active_of_replicate _ _ _ _ _
    (replicate_zero hν z a tip (remote R))]
  simpa only [List.cons_append, List.nil_append, value, points, List.map_replicate] using
    sum_normalize_at Γ hR
      (fun j => (table ν z a.2 (atom (p a) :: replicate j (spot tip a))
        (replicate (j+1) (spot (remote R) a))).re)
      (fun j => (table ν z a.2 (replicate j (spot tip a)) (replicate j (spot (remote R) a))).re) k

theorem trial_eq (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (Δ : ℝ)
    (k : ℕ) (hR : 0 < R) (p : Stage → Site) (a : Stage) :
    trial ν z Δ k R p a = sum Δ
      (fun j => value ν z (fun b => atom (p b) :: points (replicate j tip) b)
        (points (replicate (j+1) (remote R))) a / factor Δ R ^ (j+1))
      (fun j => value ν z (points (replicate j tip)) (points (replicate j (remote R))) a /
        factor Δ R ^ j) k := by
  exact (trial_eq_at hν z (Ring.homogeneous Δ) k hR p a).trans
    (normalRatio_sum Δ hR _ _ k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
