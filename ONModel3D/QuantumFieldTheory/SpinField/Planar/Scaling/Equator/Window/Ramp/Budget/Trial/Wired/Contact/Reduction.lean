module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Arrival
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Basic

/-! The mixed three-point estimate follows from one ordinary arm
in every depleted graph and the first-contact error estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open Filter NonGaussian Critical
open StatisticalMechanics.PhaseDiagram
open Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (fixed)
open Pair (graph mass panel)
open Plan.Scale (State leg leg_pos)

variable {ν : State} {a s d N : ℕ} {K D : ℝ}

theorem inner_mono {u : ℕ} (h : s ≤ u) : Pair.inner s N ⊆ Pair.inner u N := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨j,mem_left.mpr (Cut.box_subset h (mem_left.mp hj)),rfl⟩

theorem sample_mem (hN : 3*s ≤ N) (z : Site) (hz : z ∈ box (3*s)) :
    sample N z ∈ Pair.inner (4*s) N := by
  have hp : ∀ y ∈ box (3*s), 0+y ∈ box N := fun y hy => by
    rw [zero_add]
    exact Cut.box_subset hN hy
  refine Finset.mem_image.mpr ⟨place N 0 z, mem_left.mpr ?_, rfl⟩
  rw [place_eq hp z hz, zero_add]
  exact Cut.box_subset (by omega) hz

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (h : RelativeArm ν K) (hD : 0 < D) (hc : Cost a D) : Pair.Mixed ν a D := by
  filter_upwards [hc, eventually_ge_atTop 1] with L hl hL
  refine ⟨K, hK, ?_⟩
  intro s d hs hd
  have hd' : 4096*s ≤ d+1 := by
    have := Nat.le_mul_of_pos_left s hL
    omega
  filter_upwards [hl s d hs hd, h s (d+1) hs hd', eventually_ge_atTop (3*s)] with N hn he hN
  intro z hz
  let g := graph d N
  let S := Pair.inner s N
  let H := Pair.inner (4*s) N
  let B := K / ((s:ℝ)^3 * leg ν s)
  have hp : 0 ≤ B :=
    div_nonneg hK.le (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (leg_pos hν _).le)
  have h₁ : 0 ≤ B * panel s d z :=
    mul_nonneg hp (Finset.sum_nonneg fun _ _ => four_nonneg ..)
  have h₂ : 0 ≤ D * mass (a*s) d N * fixed g (some z) (Pair.inner (a*s) N) :=
    mul_nonneg (mul_nonneg hD.le (Pair.nonneg ..)) (fixed_nonneg ..)
  apply le_of_tendsto (Exterior.limit g S none (some z))
  filter_upwards [eventually_ge_atTop 0] with t ht
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg h₁ h₂)).mp
  rw [Exterior.ratio_eq _ _ _ _ ht, ENNReal.ofReal_add h₁ h₂]
  refine le_trans (arrive g S H none (some z) ht (inner_mono (by omega))
    (box (3*s)) (sample N) (sample_mem hN) hp ?_) (add_le_add le_rfl (hn z hz t ht))
  intro q hq hu hi
  exact he q hq hu fun i h' => hi _ (Finset.mem_image.mpr ⟨i, mem_left.mpr h', rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
