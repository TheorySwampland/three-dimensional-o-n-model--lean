module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shift
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Square
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! A repeated pair is controlled from both sides by the axial kernel.
For a single repeated endpoint the ordinary density pays for the other leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem band_kernel (hν : IsFreeBoundaryState betaChi ν)
    {j : ℕ} {x y : Site} (h : Band j x y) :
    amp ν (j + 8) ^ 2 ≤ U ν x x y y ∧ U ν x x y y ≤ amp ν j ^ 2 := by
  have hm : x - y ∈ box (64 * 2 ^ j) := Critical.mem_box_norm.mpr (by simpa using h.2)
  have hl : (∑ a, ((x - y) a).natAbs) ≤ 2 ^ (j + 8) := by
    refine (Charge.Cube.l1_le hm).trans ?_
    rw [pow_add]
    omega
  have hu : Dipole.Label.Far (2 ^ j) x y := by
    rw [Dipole.Label.Far, dist_eq_norm, Nat.cast_pow, Nat.cast_two]
    exact h.1
  simp only [U, ResidencePower.fourPoint_kernel hν, amp, Fusion.B,
    Qualification.amplitude, Real.sq_sqrt (Charge.axial_nonneg hν _)]
  exact ⟨(Charge.axial_antitone hν hl).trans (Charge.kernel_bounds hν _).1,
    NearLeg.Mirror.charge hν hu⟩

theorem kernel (h : Magnetic ν S z μ Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ x y : Site, Band j x y →
      c * amp ν j ^ 2 ≤ U ν x x y y ∧ U ν x x y y ≤ amp ν j ^ 2 := by
  obtain ⟨C,hC,hc⟩ := shift h 8
  have hp := sq_pos_of_pos (zero_lt_one.trans_le hC)
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr hp, fun j x y hxy => ?_⟩
  obtain ⟨hl,hu⟩ := band_kernel h.free hxy
  refine ⟨le_trans ?_ hl,hu⟩
  rw [inv_mul_le_iff₀ hp, ← mul_pow]
  exact pow_le_pow_left₀ (amp_pos h.free j).le (hc j).1 2

theorem simple (h : Magnetic ν S z μ Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ x y u : Site, Band j x u → Band j y u →
      U ν x y u u ≤ K * mass ν j * amp ν j := by
  obtain ⟨C,hC,hc⟩ := h.wide
  obtain ⟨Z,hZ,hz⟩ := NearLeg.control h.free (by norm_num : (0 : ℝ) ≤ 11 / 4) (by norm_num)
  refine ⟨Z * Critical.slidingConstant * C, mul_pos
    (mul_pos (zero_lt_one.trans_le hZ) Critical.slidingConstant_pos)
    (zero_lt_one.trans_le hC), fun j x y u hx hy => ?_⟩
  rw [U, Bridge.fourPoint_swap, NearLeg.Mirror.center h.free]
  exact Long.Outward.regular_pair h.free hZ hz (hc j)
    (by simpa using hx.1) (by simpa using hy.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
