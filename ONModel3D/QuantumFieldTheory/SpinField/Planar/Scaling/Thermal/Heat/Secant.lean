module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! A sharper one-sided bound for a two-leg outer word. Keep half the
physical separation for the two reflected norms, and vary the remaining
separation by the desired amount. No derivative in the scale or in the
temperature is required. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Critical.Drop (axial)
open Reheat (profile)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

theorem axial_step {ν : State} (h : Drop.Regular ν) (j b : ℕ) :
    |axial ν (j+j) - axial ν (j+j+b)| ≤ (b:ℝ) / (2*j+1) * axial ν j := by
  have hF := spinSignal_local ν (Drop.first 2) 0
  have hs : ({0} : Set Site) ⊆ {z | -(j:ℤ) ≤ (Normal.axis 0).ht z} := by
    rw [Set.singleton_subset_iff]
    simp
  have h₀ := (Normal.axis 0).pair_nonneg h.reflection (Set.finite_singleton 0) hs hF 0
  have hd := (Normal.axis 0).pair_diff_span_le h.reflection (Set.finite_singleton 0) hs
    (Set.finite_singleton 0) hs hF hF j b
  rw [Real.sqrt_mul_self h₀] at hd
  simpa only [Drop.pair_plane h (Pi.zero_apply 0), sub_self, Drop.planeValue_zero,
    Nat.add_zero, ← Nat.add_assoc] using hd

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {r x : ℝ}

private theorem ratio {j b : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop) (hl : ∀ n, 0 < ℓ n)
    (hr : 0 < r) (hj : Tendsto (fun n => ((j n+j n : ℕ) : ℝ)/ℓ n) atTop (𝓝 r))
    (hb : Tendsto (fun n => (b n : ℝ)/ℓ n) atTop (𝓝 (x*r))) :
    Tendsto (fun n => (b n : ℝ) / (2*j n+1)) atTop (𝓝 x) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hℓ
  have hm := hj.add (hn.const_div_atTop 1)
  rw [add_zero] at hm
  have ht := hb.div hm hr.ne'
  rw [mul_div_cancel_right₀ _ hr.ne'] at ht
  refine ht.congr fun n => ?_
  dsimp
  rw [← add_div, div_div_div_cancel_right₀ (Nat.cast_pos.mpr (hl n)).ne', Nat.cast_add, two_mul]

theorem profile_secant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hr : 0 < r) (hx : 0 ≤ x) :
    |profile P r - profile P ((1+x)*r)| ≤ x * profile P (r/2) := by
  let j (n : ℕ) := ⌊r/2 * ℓ n⌋₊
  let b (n : ℕ) := ⌊x*r * ℓ n⌋₊
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h.strict.tendsto_atTop
  have hj : Tendsto (fun n => (j n : ℝ)/ℓ n) atTop (𝓝 (r/2)) :=
    (tendsto_nat_floor_mul_div_atTop (half_pos hr).le).comp hn
  have hb : Tendsto (fun n => (b n : ℝ)/ℓ n) atTop (𝓝 (x*r)) :=
    (tendsto_nat_floor_mul_div_atTop (mul_nonneg hx hr.le)).comp hn
  have hd : Tendsto (fun n => ((j n+j n : ℕ) : ℝ)/ℓ n) atTop (𝓝 r) := by
    simpa only [Nat.cast_add, add_div, add_halves] using hj.add hj
  have he : Tendsto (fun n => ((j n+j n+b n : ℕ) : ℝ)/ℓ n) atTop (𝓝 ((1+x)*r)) := by
    rw [add_mul, one_mul]
    simpa only [Nat.cast_add, add_div] using hd.add hb
  have h₁ := Reheat.tendsto_axial hν hS hp h hT ht hr (y := fun n => j n + j n) hd
  have h₂ := Reheat.tendsto_axial hν hS hp h hT ht (by positivity : 0 < (1+x)*r)
    (y := fun n => j n + j n + b n) he
  have h₃ := Reheat.tendsto_axial hν hS hp h hT ht (half_pos hr) hj
  have h₄ := ratio h.strict.tendsto_atTop h.pos hr hd hb
  refine le_of_tendsto_of_tendsto (h₁.sub h₂).abs (h₄.mul h₃) ?_
  filter_upwards [Reheat.eventually_band hT ht h.strict.tendsto_atTop] with n hβ
  have hu := axial_step (free_regular (Length.in_band hβ)) (j n) (b n)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
