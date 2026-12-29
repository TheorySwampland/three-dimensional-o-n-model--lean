module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Mirror
public import NonzeroQFT.HankelBump
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A single smooth magnetic window of mass one. We retain the actual
discrete Riemann mass so no mesh-dependent test is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Recovery (location)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p f : RealTest} {b : ℝ} {n : ℕ}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}

def weight (f : RealTest) (a : Spacing) (x : Site) := a.val ^ 3 * f (location a x)

def mass (f : RealTest) (a : Spacing) := ∑' x, weight f a x

def window (ν : Bond.State) (S : LatticeFamily) (p : RealTest)
    (n : ℕ) (hn : 0 < n) (f : RealTest) (c : Fin 2) : Observable :=
  fun σ => ((probeUnit ν S p (reciprocal n hn)).val •
    S (reciprocal n hn) σ) (componentTest c f)

theorem weight_nonneg (hf : IsUnitBumpAt f 0 b) (a : Spacing) (x : Site) :
    0 ≤ weight f a x := mul_nonneg (pow_nonneg a.property.le _) (hf.nonneg _)

theorem mass_limit (hf : IsUnitBumpAt f 0 b) (hu' : StrictMono u) :
    Tendsto (fun i => mass f (reciprocal (u i) (hu i))) atTop (𝓝 1) := by
  rw [← hf.mass]
  exact Recovery.Block.Union.Boundary.Integral.riemann
    (vanishing_reciprocal hu' hu) f.continuous hf.hasCompactSupport

private theorem located (hf : IsUnitBumpAt f 0 b) (hn : 0 < n)
    (x : Site) (hx : x ∉ box ⌊b * (n:ℝ)⌋₊) : f (location (reciprocal n hn) x) = 0 := by
  by_contra he
  have hs := Metric.mem_closedBall.mp (hf.support he)
  rw [dist_zero_right] at hs
  apply hx
  refine mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro i
  rw [Int.norm_eq_abs]
  have hi := (norm_le_pi_norm (location (reciprocal n hn) x) i).trans hs
  change ‖(n:ℝ)⁻¹ * (x i:ℝ)‖ ≤ b at hi
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹),
    inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hn)] at hi
  rw [← Int.cast_abs] at hi
  have ht : |x i| < (⌊b * (n:ℝ)⌋₊:ℤ) + 1 := by
    exact_mod_cast hi.trans_lt (Nat.lt_floor_add_one _)
  exact_mod_cast Int.le_of_lt_add_one ht

theorem mass_eq (hf : IsUnitBumpAt f 0 b) (hn : 0 < n) :
    mass f (reciprocal n hn) =
      ∑ x ∈ box ⌊b * (n:ℝ)⌋₊, weight f (reciprocal n hn) x := by
  refine tsum_eq_sum fun x hx => ?_
  rw [weight, located hf hn x hx, mul_zero]

theorem window_eq (hS : IsRawField S) (hf : IsUnitBumpAt f 0 b)
    (hn : 0 < n) (c : Fin 2) :
    window ν S p n hn f c =
      ∑ x ∈ box ⌊b * (n:ℝ)⌋₊,
        weight f (reciprocal n hn) x • ((probeUnit ν S p (reciprocal n hn)).val • field x c) := by
  funext σ
  let δ := reciprocal n hn
  let g := fun x => weight f δ x * ((probeUnit ν S p δ).val * (σ x).val c)
  have he : HasSum g (window ν S p n hn f c σ) := by
    refine (((lattice_scaled hS (probeUnit ν S p)) δ).2 σ
      (componentTest c f)).congr_fun fun x => ?_
    unfold g weight
    rw [mul_mul_mul_comm]
    exact congrArg (δ.val ^ 3 * (probeUnit ν S p δ).val * ·)
      (inner_componentTest (N := 2) c f (location δ x) (σ x).val).symm
  refine he.tsum_eq.symm.trans ?_
  rw [tsum_eq_sum (s := box ⌊b * (n:ℝ)⌋₊) ?_, Finset.sum_apply]
  · rfl
  intro x hx
  simp only [g, weight, δ, located hf hn x hx, mul_zero, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
end
