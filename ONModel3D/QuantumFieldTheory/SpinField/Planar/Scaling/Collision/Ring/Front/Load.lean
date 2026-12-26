module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Definition

/-! Multiplication by one spin unit per leg cancels the lattice
normalization of the endpoint weights. Each negative leg retains its
own radius factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica
open Free (Legs)

theorem spinUnit_mul_leftUnit (z : UnitFn) (n : ℕ) :
    spinUnit z n * leftUnit z n = 32 := by
  rw [leftUnit, mul_div_cancel₀ _ (spinUnit_pos z n).ne']

theorem scaled_load_at (z : UnitFn) (Γ : Gauge) (n : ℕ) (b : Site → ℝ) (P N : Legs) :
    spinUnit z n ^ (P.length + N.length) *
      Probe.load (fun _ => leftUnit z n) (budgetAt z Γ n b) P N = massAt Γ b P N := by
  simp only [Probe.load, budgetAt, rightUnitAt, List.prod_map_mul, List.map_const',
    List.prod_replicate, massAt]
  rw [← mul_assoc (leftUnit z n ^ P.length), ← pow_add, ← mul_assoc, ← mul_pow,
    spinUnit_mul_leftUnit]

theorem abs_scaled_le_at {z : UnitFn} {Γ : Gauge} {n : ℕ} {b : Site → ℝ} {P N : Legs}
    {c x : ℝ} (h : |x| ≤ c * Probe.load (fun _ => leftUnit z n) (budgetAt z Γ n b) P N) :
    |spinUnit z n ^ (P.length + N.length) * x| ≤ c * massAt Γ b P N := by
  have hn := pow_nonneg (spinUnit_pos z n).le (P.length + N.length)
  rw [abs_mul, abs_of_nonneg hn, ← scaled_load_at z Γ n, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h hn

theorem scaled_load (z : UnitFn) (Δ : ℝ) (n : ℕ) (b : Site → ℝ) (P N : Legs) :
    spinUnit z n ^ (P.length + N.length) *
      Probe.load (fun _ => leftUnit z n) (budget z Δ n b) P N = mass Δ b P N :=
  scaled_load_at z (homogeneous Δ) n b P N

theorem abs_scaled_le {z : UnitFn} {Δ : ℝ} {n : ℕ} {b : Site → ℝ} {P N : Legs}
    {c x : ℝ} (h : |x| ≤ c * Probe.load (fun _ => leftUnit z n) (budget z Δ n b) P N) :
    |spinUnit z n ^ (P.length + N.length) * x| ≤ c * mass Δ b P N :=
  abs_scaled_le_at (Γ := homogeneous Δ) (b := b) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
