module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Pair

/-! The local and distant columns of one table share the same
sequence of states. Only their normalizing factors differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Pole (ends tip remote)
open List (replicate)

export FirstZero.Orbit.Leg (outside cone cone_le cone_le_full cone_fst cone_snd cone_snd_atTop
  outside_fst outside_snd outside_snd_atTop cone_coord tendsto_of_cone)

variable {I : Type} [DecidableEq I]

def rankedAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (R t : ℝ)
    (x : I → Point 2) (p : I) (v : Point 2) : Stable.Data I :=
  Stable.scaled (fun P N => (joint U ν z (P.map x)
    (N.map fun j => if j = p then remote R else v) : ℂ))
    (fun _ => 1) (fun j => if j = p then (Γ.radial R)⁻¹ else t)

def highAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (a : Point 2 × ℝ) :=
  rankedAt U ν z Γ a.2 (Γ.kernel 0 a.1)⁻¹ ends true a.1

theorem ranked_remote_at (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (R t : ℝ)
    (x : I → Point 2) (p : I) (v : Point 2) (P : List I) (k : ℕ) :
    rankedAt U ν z Γ R t x p v P (replicate k p) =
      ((joint U ν z (P.map x) (replicate k (remote R)) / Γ.radial R ^ k : ℝ) : ℂ) := by
  simp [rankedAt, Stable.scaled, List.map_const', List.prod_replicate, div_eq_mul_inv, mul_comm]

theorem ranked_local_at (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (R t : ℝ)
    (x : I → Point 2) (p : I) (v : Point 2) (P : List I) (k : ℕ) {l : I} (hl : l ≠ p) :
    rankedAt U ν z Γ R t x p v P (l :: replicate k p) =
      ((t * joint U ν z (P.map x) (v :: replicate k (remote R)) / Γ.radial R ^ k : ℝ) :
        ℂ) := by
  simp [rankedAt, Stable.scaled, List.map_const', List.prod_replicate, hl, div_eq_mul_inv,
    mul_right_comm]

theorem high_two_at (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge)
    (k : ℕ) (a : Point 2 × ℝ) :
    Top.D (highAt U ν z Γ a) (false :: replicate (k+1) true) true false (k+1) 2 =
      farAt U ν z Γ k a.1 a.2 := by
  rw [Top.D, highAt, ranked_local_at U _ _ _ _ _ _ _ _ _ _ Bool.false_ne_true,
    Complex.ofReal_re, show k+1+1-2 = k by omega, List.map_append, List.map_replicate,
    List.map_replicate]
  change (Γ.kernel 0 a.1)⁻¹ *
    joint U ν z ([0, 0] ++ replicate k tip) ([a.1] ++ replicate (k+1) (remote a.2)) /
      Γ.radial a.2 ^ (k+1) = _
  rw [farAt, inv_mul_eq_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
end
