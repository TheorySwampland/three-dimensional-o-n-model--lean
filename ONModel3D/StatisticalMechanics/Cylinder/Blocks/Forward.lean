module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Gap
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import Mathlib.Tactic

/-! Travelling between translated copies by short positive steps along the three axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open FixedCenter.Large.Spectrum (step_zero step_one step_two)
open Cylinder.Periodic (T)

variable {N L : ℕ+} {n : ℕ} [NeZero n] {c : Fin N}
    {ρ : ProbabilityMeasure (PeriodicConfig N (T n L))} {B : Finset (T n L)} {b : ℝ}

theorem forward (hρ : StationaryPeriod ρ) (hb : 0 ≤ b)
    (h : ∀ i, travel ρ c B (step (prismMap n L.val) i) ≤ b)
    {x y z k : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) :
    travel ρ c B (x,y,z) ≤ 3 * k * b := by
  let v := step (prismMap n L.val)
  have he : ((x,y,z) : T n L) = x • v 0 + y • v 1 + z • v 2 := by
    unfold v
    rw [step_zero, step_one, step_two]
    ext <;> simp [nsmul_eq_mul]
  have h1 {a : ℕ} (ha : a ≤ k) (i : Fin 3) : travel ρ c B (a • v i) ≤ k * b :=
    (travel_nsmul hρ c B a _).trans ((mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg a)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hb))
  rw [he]
  refine (travel_add hρ c B _ _).trans ((add_le_add ((travel_add hρ c B _ _).trans
    (add_le_add (h1 hx 0) (h1 hy 1))) (h1 hz 2)).trans_eq ?_)
  ring

theorem forward_all (hρ : StationaryPeriod ρ) (hb : 0 ≤ b)
    (h : ∀ i, travel ρ c B (step (prismMap n L.val) i) ≤ b)
    (hn : L.val ≤ n) (a : T n L) : travel ρ c B a ≤ 3 * n * b := by
  have hc := forward hρ hb h (ZMod.val_lt a.1).le ((ZMod.val_lt a.2.1).le.trans hn)
    ((ZMod.val_lt a.2.2).le.trans hn)
  simpa using hc

theorem forward_corner (hρ : StationaryPeriod ρ) (hb : 0 ≤ b)
    (h : ∀ i, travel ρ c B (step (prismMap n L.val) i) ≤ b)
    (k : ℕ) (a : Site) (ha : a ∈ Typical.cube 2) :
    travel ρ c B (prismMap n L.val (k • a)) ≤ 3 * k * b := by
  have hn (j : Fin 3) : (k • a) j = (((k • a) j).toNat : ℤ) ∧ ((k • a) j).toNat ≤ k := by
    rw [Pi.smul_apply, nsmul_eq_mul]
    rcases Typical.corner ha j with hj | hj <;> simp [hj]
  let z (j : Fin 3) := ((k • a) j).toNat
  have he : prismMap n L.val (k • a) = ((z 0,z 1,z 2) : T n L) := by
    change (((k • a) 0 : ZMod n), ((k • a) 1 : ZMod L.val), ((k • a) 2 : ZMod L.val)) = _
    rw [(hn 0).1, (hn 1).1, (hn 2).1, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  rw [he]
  exact forward hρ hb h (hn 0).2 (hn 1).2 (hn 2).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
