module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Bare

/-! Separate all shifted spin sites and compare the report radius with the fixed wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Stress (position)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing probe kernel windowBox grid factor)
open Selection.Network.Eliminate.Origin.Cap.Law (Spread half_floor)
open Selection.Network.Eliminate.Origin.Cap.Traction (position_norm bare_fits)
open Selection.Observation.Estimate.Discrete.Common.Stokes (grid_distance reportBox report_bounds)
open Response.Root (Scale)
open Response.Local (width)

variable {m n : ℕ} {A h ρ : ℝ}

theorem position_sub (a : Spacing) (x y : Site) :
    position a (x - y) = position a x - position a y := by
  ext i
  simp [position,mul_sub]

theorem apart_grid (s : Scale n A h) {x : Fin m → Site} {R : Finset Site} {a : Site}
    {v : Fin m → Site} (hhalf : ρ * n / 2 ≤ (⌊ρ*n⌋₊:ℝ))
    (hfit : 2 * reportBox n A h ≤ ⌊ρ*n⌋₊)
    (hx : Spread ⌊ρ*n⌋₊ x R) (ha : a ∈ R) (hv : v ∈ grid m n h) :
    Read.Apart ρ (position (mesh n) ∘ (fun i => (x+v) i - a)) := by
  have hℓ : 1 ≤ (n:ℝ)*h := (by norm_num : (1:ℝ) ≤ 4).trans s.length
  have hr := (report_bounds s).1
  have hr' : 1 ≤ reportBox n A h :=
    Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith only [hr,hℓ])
  obtain ⟨h₁,h₂⟩ := grid_distance hℓ (show 2 ≤ ⌊ρ*n⌋₊ by omega)
    (hr.trans (Nat.cast_le.mpr (by omega))) hx.1 (hx.2 a ha) hv
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr s.positive
  constructor
  · intro i
    rw [Function.comp_apply,position_sub,position_norm s.positive,norm_sub_rev,
      le_div_iff₀ hn]
    linarith only [hhalf,h₂ i,Nat.cast_nonneg (α := ℝ) ⌊ρ*n⌋₊]
  intro i j hij
  rw [Function.comp_apply,Function.comp_apply,position_sub,position_sub,sub_sub_sub_cancel_right,
    position_norm s.positive,le_div_iff₀ hn]
  linarith only [hhalf,h₁ i j hij,Nat.cast_nonneg (α := ℝ) ⌊ρ*n⌋₊]

/-- Compare the Taylor radius to the wall at a fixed positive distance. -/
theorem radii (hA : 0 ≤ A) (hρ : 0 < ρ) (b : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, Scale n A h ∧
      b ≤ reportBox n A h ∧ 2 * reportBox n A h ≤ ⌊ρ*n⌋₊ ∧
      (reportBox n A h : ℝ) / ⌊ρ*n⌋₊ ≤ (206/ρ) * width A h := by
  filter_upwards [bare_fits hA hρ 2,Response.Coarse.positive] with h hf hh
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hh
  filter_upwards [hf,half_floor hρ,hl.eventually_ge_atTop b] with n ⟨s,hs⟩ hn hb
  refine ⟨s,?_,hs,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [(report_bounds s).1,hb,Nat.cast_nonneg (α := ℝ) b]
  have hw : 0 < width A h := mul_pos s.spacing (zero_lt_one.trans_le s.depth)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hn.2)]
  refine (report_bounds s).2.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hn.2 (by positivity)))
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
