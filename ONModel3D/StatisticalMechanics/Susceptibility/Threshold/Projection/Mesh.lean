module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
import Mathlib.Tactic.Ring

/-! Use four times the peak radius as the index of the thermal lattice
field. This makes the exterior normalization identical, including the
integer choice of the inner dyadic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Bond (width)
open scoped Topology

def mesh (s n : ℕ → ℕ) (i : ℕ) : ℕ := 4 * 2^(n i) * s i

variable {ν : State} {s n : ℕ → ℕ} {X : ℕ → C(SpinConfiguration 2, ℝ)}
    {l : Filter ℕ} {i k : ℕ}

theorem width_mesh (s n : ℕ → ℕ) (i : ℕ) :
    width 1 (mesh s n i) = (2:ℝ)^(n i)*s i := by
  simp only [width,mesh,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  ring

theorem width_scaled (a : ℝ) (u : ℕ) : width a u = a * width 1 u := by
  rw [width,width,one_mul,mul_div_assoc]

theorem mesh_D (ν : State) (s n : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2, ℝ)) (i : ℕ) :
    D ν (X i) (width 1 (mesh s n i)) = dyadic ν s X i (n i) := by
  rw [width_mesh]
  rfl

theorem mesh_pos (hs : 0 < s i) : 0 < mesh s n i := by
  unfold mesh
  positivity

theorem mesh_late (hs : Tendsto s l atTop) (n : ℕ → ℕ) : Tendsto (mesh s n) l atTop :=
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by positivity)) hs

theorem mesh_small (s : ℕ → ℕ) (hn : Tendsto n l atTop) (L : ℕ) :
    ∀ᶠ i in l, L * s i ≤ mesh s n i := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp hn
  filter_upwards [ht.eventually (eventually_ge_atTop L)] with i hi
  exact Nat.mul_le_mul_right _ (hi.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem mesh_inner (s : ℕ → ℕ) (hk : k ≤ n i) :
    (2:ℕ)^k * mesh s (fun j => n j - k) i = mesh s n i := by
  rw [mesh,mesh, ← mul_assoc, mul_left_comm, ← pow_add, Nat.add_sub_of_le hk]

theorem relative_radius (s : ℕ → ℕ) (hn : Tendsto n l atTop) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, (s i : ℝ) ≤ width a (mesh s n i) := by
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).comp hn).const_mul_atTop ha
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
  rw [width_scaled,width_mesh,← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hi

theorem inward_mesh (ν : State) (s n : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2, ℝ))
    {k i : ℕ} (hk : k ≤ n i) :
    Orbit.inward (dyadic ν s X) n k i =
      D ν (X i) (width (((2:ℝ)^k)⁻¹) (mesh s n i)) / D ν (X i) (width 1 (mesh s n i)) := by
  rw [width_scaled, width_mesh, ← mul_assoc, mul_comm ((2:ℝ)^k)⁻¹, ← pow_sub₀ _ two_ne_zero hk]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
