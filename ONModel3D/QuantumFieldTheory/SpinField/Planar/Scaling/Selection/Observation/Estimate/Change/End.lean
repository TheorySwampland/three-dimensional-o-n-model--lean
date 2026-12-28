module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Width

/-! # A uniform terminal cost at a fixed positive mesh fraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured
open scoped Topology

variable {ν : Law} {A t u : ℝ} {n k : ℕ}

/-- At all sufficiently small fixed fractions the wall of radius n
already contains both the reporting mesh and its short average. -/
theorem fits (hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ n : ℕ, 8 ≤ (n:ℝ)*t →
      2 * support (fun _ => t) 102 A n < n := by
  have hD := zero_lt_one.trans_le (ratio_one (by norm_num : (102:ℝ) ≤ 102) 0)
  have hs := (Response.Coarse.width_tends A).eventually_le_const
    (by positivity : 0 < 1 / (2 * ratio 102 0))
  filter_upwards [Response.Coarse.positive,Response.Coarse.small,hs] with t ht ht' hw n hℓ
  let g := fun _ : ℕ => t
  change 8 ≤ length g n at hℓ
  have hM : 1 ≤ depth A (g n) := depth_one hA ht ht'
  have hmargin : g n * depth A (g n) ≤ 1 / (2 * ratio 102 0) := hw
  have hreach : 2 * reach 0 (support g 102 A n) ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left
      (reach_le (by norm_num : (102:ℝ) ≤ 102) hM hℓ 0) zero_le_two).trans ?_
    rw [length,mul_assoc (n:ℝ)]
    rw [le_div_iff₀ (by positivity)] at hmargin
    exact le_trans (le_of_eq (by ring))
      (mul_le_of_le_one_left (Nat.cast_nonneg n) hmargin)
  have he : 0 < support g 102 A n := Nat.cast_pos.mp
    ((by positivity : 0 < length g n).trans_le
      (support_le (by norm_num : (102:ℝ) ≤ 102) hM hℓ))
  have hl := (reach_lower 0 (support g 102 A n)).1
  change 2 * support g 102 A n < n
  omega

def endCost (G A t : ℝ) : ℝ :=
  18 * G * t⁻¹^3 * depth A t ^ (24:ℝ) + 216 * G * t⁻¹^11 * depth A t ^ (24:ℝ)

theorem endCost_mono (hA : 0 ≤ A) {G : ℝ} (hG : 0 ≤ G)
    (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ 1) :
    endCost G A t ≤ endCost G A u := by
  have hp := hu.trans_le hut
  have hd : depth A t ≤ depth A u := by
    refine Real.rpow_le_rpow ?_ ?_ hA
    · exact zero_le_one.trans (le_add_of_nonneg_right
        (Real.log_nonneg ((one_le_div hp).mpr ht)))
    exact add_le_add_right (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hu hut)) _
  have hn := zero_lt_one.trans_le (depth_one hA hp ht)
  have hi := one_div_le_one_div_of_le hu hut
  rw [one_div,one_div] at hi
  unfold endCost
  gcongr

theorem end_value (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hn : 0 < n) (ht : 0 < t) (ht' : t ≤ 1)
    (hℓ : 8 ≤ n*t) (hr : 2 * support (fun _ => t) 102 A n < n) :
    total (atWidth (Net.reading W ν Y k) A n t) n ≤ endCost (gridCost W k) A t := by
  let g : ℕ → ℝ := fun _ => t
  let U := Net.reading W ν Y k
  let B := gridCost W k * intensity n t (depth A t) 24
  have hh := width_data hν W Y hk hA ht ht' (by linarith only [hℓ] : 4 ≤ n*t)
  have hf (a : Part) := sensor hν W Y hk (same (t := g) hn ht ht') hA
    (le_refl 102) (le_refl 24) hℓ a
  have h₁ (a : Part) : (n:ℝ)^3 * prediction (scalar a (atWidth U A n t)) n ≤
      (n:ℝ)^3 * (2*B) := by
    rw [atWidth, reading, scalar_smooth]
    exact mul_le_mul_of_nonneg_left ((hf a).mean n hr) (by positivity)
  have h₂ (a : Part) : (n:ℝ)^4 * prediction (derivative 0 (scalar a (atWidth U A n t))) n ≤
      (n:ℝ)^4 * (24*B / (n*t^8)) := by
    rw [atWidth, reading, scalar_smooth]
    exact mul_le_mul_of_nonneg_left ((hf a).gradient n hr) (by positivity)
  refine (hh.total_le h₁ h₂).trans_eq ?_
  have hn' : 0 < (n:ℝ) := by positivity
  unfold B intensity endCost
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
