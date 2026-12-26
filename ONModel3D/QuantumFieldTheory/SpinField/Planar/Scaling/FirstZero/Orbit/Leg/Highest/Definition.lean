module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Filter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Scale

/-! A negative remote label has reciprocal weight in the two-point
unit at radius R. A local negative label carries its own weight. The
underlying table always uses the same chosen lattice tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)
open Pole (ends remote)
open Collision.Ring (factor)
open List (replicate)

variable {I : Type} [DecidableEq I] {ν : State} {z : UnitFn} {Δ : ℝ}

def ranked (U : Tail) (ν : State) (z : UnitFn) (Δ R t : ℝ) (x : I → Point 2) (p : I) (v : Point 2) :
    Stable.Data I :=
  Stable.scaled (fun P N => (joint U ν z (P.map x)
    (N.map fun j => if j = p then remote R else v) : ℂ))
    (fun _ => 1) (fun j => if j = p then (factor Δ R)⁻¹ else t)

def high (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (a : Point 2 × ℝ) :=
  ranked U ν z Δ a.2 (powerKernel Δ 0 a.1)⁻¹ ends true a.1

def rankedAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (R t : ℝ)
    (x : I → Point 2) (p : I) (v : Point 2) : Stable.Data I :=
  Stable.scaled (fun P N => (joint U ν z (P.map x)
    (N.map fun j => if j = p then remote R else v) : ℂ))
    (fun _ => 1) (fun j => if j = p then (Γ.radial R)⁻¹ else t)

def highAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (a : Point 2 × ℝ) :=
  rankedAt U ν z Γ a.2 (Γ.kernel 0 a.1)⁻¹ ends true a.1

theorem ranked_result_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge)
    (x : I → Point 2) (p : I) {t R : ℝ} {v : Point 2} (ht : 0 ≤ t) (hr : 0 < R)
    (he : ∀ i, x i ≠ remote R) (hv : ∀ i, x i ≠ v) :
    Stable.Result (rankedAt U ν z Γ R t x p v) := by
  have hd (i j : I) : x i ≠ if j = p then remote R else v := by
    split
    · exact he i
    · exact hv i
  refine (joint_result_sep U h x _ hd).scale _ _ (fun _ => zero_le_one) ?_
  intro j
  change 0 ≤ if j = p then (Γ.radial R)⁻¹ else t
  split
  · exact (inv_pos.mpr (Γ.positive hr)).le
  · exact ht

theorem ranked_remote_at (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (R t : ℝ)
    (x : I → Point 2) (p : I) (v : Point 2) (P : List I) (k : ℕ) :
    rankedAt U ν z Γ R t x p v P (replicate k p) =
      ((joint U ν z (P.map x) (replicate k (remote R)) / Γ.radial R ^ k : ℝ) : ℂ) := by
  simp [rankedAt, Stable.scaled, List.map_const', List.prod_replicate, div_eq_mul_inv, mul_comm]

theorem ranked_local_at (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (R t : ℝ)
    (x : I → Point 2) (p : I) (v : Point 2) (P : List I) (k : ℕ) {l : I} (hl : l ≠ p) :
    rankedAt U ν z Γ R t x p v P (l :: replicate k p) =
      ((t * joint U ν z (P.map x) (v :: replicate k (remote R)) / Γ.radial R ^ k : ℝ) :
        ℂ) := by
  simp [rankedAt, Stable.scaled, List.map_const', List.prod_replicate, hl, div_eq_mul_inv,
    mul_right_comm]

theorem ranked_result (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (x : I → Point 2) (p : I) {t R : ℝ} {v : Point 2} (ht : 0 ≤ t) (hr : 0 < R)
    (he : ∀ i, x i ≠ remote R) (hv : ∀ i, x i ≠ v) :
    Stable.Result (ranked U ν z Δ R t x p v) := by
  have _ := hg
  exact ranked_result_at U h.separated (Ring.homogeneous Δ) x p ht hr he hv

theorem ranked_remote (U : Tail) (ν : State) (z : UnitFn) (Δ R t : ℝ) (x : I → Point 2)
    (p : I) (v : Point 2) (P : List I) (k : ℕ) :
    ranked U ν z Δ R t x p v P (replicate k p) =
      ((joint U ν z (P.map x) (replicate k (remote R)) / factor Δ R ^ k : ℝ) : ℂ) :=
  ranked_remote_at U ν z (Ring.homogeneous Δ) R t x p v P k

theorem ranked_local (U : Tail) (ν : State) (z : UnitFn) (Δ R t : ℝ) (x : I → Point 2)
    (p : I) (v : Point 2) (P : List I) (k : ℕ) {l : I} (hl : l ≠ p) :
    ranked U ν z Δ R t x p v P (l :: replicate k p) =
      ((t * joint U ν z (P.map x) (v :: replicate k (remote R)) / factor Δ R ^ k : ℝ) :
        ℂ) :=
  ranked_local_at U ν z (Ring.homogeneous Δ) R t x p v P k hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
end
