module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Mesh
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Reference
import Mathlib.Tactic.Ring

/-! Place the inner and outer records in the same physical units.
A change in the first dyadic level moves the base radius but leaves
the terminal mesh unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Bond (width)

variable {ν : State} {s n t k : ℕ → ℕ} {X : ℕ → C(SpinConfiguration 2, ℝ)}
    {ρ R U c C : ℝ} {A : ℕ → ℝ} {i : ℕ}

/-- A true maximum controls the past with constant one. -/
theorem peak_record (h : Orbit.Peak (dyadic ν s X) R n) :
    ∀ᶠ i in atTop, Orbit.History (dyadic ν s X i) 0 (n i) R 1 1 := by
  filter_upwards [h.height.eventually (eventually_ge_atTop 1)] with i hi
  refine ⟨hi,fun j _ hj => ?_⟩
  simpa only [Nat.sub_sub_self hj,one_mul] using h.inner i (n i - j) (Nat.sub_le ..)

/-- The fixed inside level is chosen before the limit over the row. -/
theorem inner_record (h : Orbit.Inside (dyadic ν s X) n U k A) (j : ℕ) :
    ∀ᶠ i in atTop, Orbit.History (dyadic ν s X i) 0 (n i-k j) U 1 2 := by
  filter_upwards [(h.height j).eventually (eventually_ge_atTop 1),h.history j] with i hi hh
  exact ⟨hi,fun l _ => hh.2 l⟩

def rebase (s t : ℕ → ℕ) (i : ℕ) : ℕ := 2^(t i) * s i

theorem rebase_late {l : Filter ℕ} (hs : Tendsto s l atTop) (t : ℕ → ℕ) :
    Tendsto (rebase s t) l atTop :=
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by positivity)) hs

theorem rebase_mesh (s : ℕ → ℕ) (ht : t i ≤ k i) :
    mesh (rebase s t) (fun j => k j - t j) i = mesh s k i := by
  rw [mesh,mesh,rebase,mul_assoc, ← mul_assoc ((2:ℕ) ^ _), ← pow_add,Nat.sub_add_cancel ht,
    mul_assoc]

theorem rebase_dyadic (s t : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2,ℝ)) (i j : ℕ) :
    dyadic ν (rebase s t) X i j = dyadic ν s X i (t i+j) := by
  rw [dyadic,dyadic,rebase,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc, mul_comm ((2:ℝ)^j), ← pow_add]

theorem rebase_record (ht : t i ≤ k i)
    (h : Orbit.History (dyadic ν s X i) (t i) (k i) R c C) :
    Orbit.History (dyadic ν (rebase s t) X i) 0 (k i - t i) R c C := by
  constructor
  · rw [rebase_dyadic,Nat.add_sub_of_le ht]
    exact h.start
  intro j _ hj
  rw [rebase_dyadic,rebase_dyadic,Nat.add_sub_of_le ht,Nat.sub_sub]
  exact h.compare _ (Nat.le_add_right ..) (by omega)

theorem record_positive (hc : 0 < c)
    (h : Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C) :
    0 < D ν (X i) (width 1 (mesh s n i)) := by
  rw [mesh_D]
  exact pos_of_mul_pos_right (hc.trans_le h.start) (by positivity)

theorem record_start (h : Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C) :
    c * (s i:ℝ)^ρ ≤ (width 1 (mesh s n i))^ρ * D ν (X i) (width 1 (mesh s n i)) := by
  rw [width_mesh,dyadic_height,mul_comm c]
  exact mul_le_mul_of_nonneg_left h.start (by positivity)

theorem record_envelope (hρ : 0 ≤ ρ) (hs : 0 < s i)
    (h : Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C)
    (x : ℝ) (hl : s i ≤ x) (hu : x ≤ width 1 (mesh s n i)) :
    x^ρ * D ν (X i) x ≤ ((2:ℝ)^ρ * C) *
      ((width 1 (mesh s n i))^ρ * D ν (X i) (width 1 (mesh s n i))) := by
  rw [width_mesh] at hu ⊢
  rw [mul_assoc]
  refine envelope hρ hs ?_ hl hu
  intro j hj
  rw [dyadic_height,dyadic_height]
  have hv := h.compare j (Nat.zero_le _) hj
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ ((2:ℝ)^ρ)^j)) (by positivity : 0 ≤ (s i:ℝ)^ρ)).trans_eq ?_
  rw [mul_assoc C,mul_left_comm _ C, ← mul_assoc (((2:ℝ)^ρ)^j), ← pow_add, Nat.add_sub_of_le hj]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
