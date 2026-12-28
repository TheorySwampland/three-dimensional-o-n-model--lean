module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Decay

/-! Fitting the enlarged support into a fixed physical distance.
The support still diverges in lattice units when the relative report
spacing is held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


variable {A C ρ h : ℝ}

theorem radius_tends (hC : 0 < C) (hp : 0 < h) (hd : 0 < depth A h) :
    Tendsto (reportRadius (fun _ => h) C A) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  exact tendsto_nat_ceil_atTop.comp ((ht.const_mul_atTop hC).atTop_mul_const hd)

theorem radius_bound (hC : 0 < C) (hρ : 0 < ρ) (A : ℝ) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      k * reportRadius (fun _ => h) C A n ≤ ⌊ρ * n⌋₊ ∧
      (reportRadius (fun _ => h) C A n : ℝ) / ⌊ρ * n⌋₊ ≤
        (4*C/ρ) * Local.width A h := by
  have he := (width_tends A).const_mul ((k : ℝ) * (2*C))
  rw [mul_zero] at he
  have hg : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [positive, depth_pos A, he.eventually_le_const hρ]
    with h hp hd hsmall
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  filter_upwards [((ht.const_mul_atTop hC).atTop_mul_const hd).eventually_ge_atTop 1,
    hg.eventually_ge_atTop 2] with n hn hn'
  change 1 ≤ C * ((n:ℝ) * h) * depth A h at hn
  have hlow : ρ * (n:ℝ) / 2 ≤ ⌊ρ * n⌋₊ := by linarith [Nat.lt_floor_add_one (ρ * n)]
  have hpos : 0 < (⌊ρ * n⌋₊ : ℝ) := by linarith
  have hu : (reportRadius (fun _ => h) C A n : ℝ) ≤ 2 * C * (n * h) * depth A h := by
    have hb := Nat.ceil_lt_add_one (zero_le_one.trans hn)
    change (⌈C * ((n:ℝ) * h) * depth A h⌉₊ : ℝ) ≤ _
    linarith
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)).trans ?_
    exact le_trans (le_of_eq (by unfold Local.width; ring))
      (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n))
  · have hW : 0 < Local.width A h := mul_pos hp hd
    rw [div_le_iff₀ hpos]
    refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity)))
    apply le_of_eq
    unfold Local.width
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
