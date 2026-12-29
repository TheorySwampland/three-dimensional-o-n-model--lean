module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical MeasureTheory Observation QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p ψ : RealTest}
    {x : ℝ} {m n L : ℕ} {i : Site}

private theorem outside_descendant (hy : 4 * (width m : ℝ)^n ≤ Real.exp x)
    (hi : i ∈ box (radius m 0 n)) {z : Site}
    (hz : z ∉ box (radius m (roundedRadius (Real.exp x)) n)) :
    1/4 < ‖latticePoint (Speed.spacing x).val z - Root.embed i‖ := by
  let a := (width m : ℝ)^n
  let y := Real.exp x
  have ha : 1 ≤ a := one_le_pow₀ (Nat.one_le_cast.mpr (width_pos m))
  have hir : ‖Root.embed i‖ ≤ (radius m 0 n : ℝ) :=
    (Grid.norm_embed i).trans_le (mem_box_norm.mp hi)
  have hwidth : 2 * (radius m 0 n : ℝ) + 1 = a := by
    have hb : (width (radius m 0 n) : ℝ) = a := by
      rw [width_radius, show width 0 = 1 by rfl, one_mul, Nat.cast_pow]
    simpa only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hb
  have hshift : ‖Root.embed i‖ ≤ (a-1)/2 := by linarith only [hir, hwidth]
  have hround := (abs_le.mp (round_width_iterate (Real.exp_nonneg x) m n)).1
  change -a ≤ (↑(2 * radius m (roundedRadius y) n + 1 : ℕ) : ℝ) - y*a at hround
  push_cast at hround
  have hrad : (y*a-a-1)/2 ≤ (radius m (roundedRadius y) n : ℝ) := by
    linarith only [hround]
  have hsite : (radius m (roundedRadius y) n : ℝ) < ‖z‖ :=
    lt_of_not_ge fun h => hz (mem_box_norm.mpr h)
  have hscale : y * ‖latticePoint (Speed.spacing x).val z‖ = ‖z‖ := by
    rw [norm_sample_site, ← mul_assoc]
    change Real.exp x * Real.exp (-x) * ‖z‖ = ‖z‖
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hy0 : 0 ≤ y := Real.exp_nonneg x
  have htri := mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (latticePoint (Speed.spacing x).val z) (Root.embed i)) hy0
  rw [hscale, mul_add] at htri
  change 4*a ≤ y at hy
  by_contra! h
  have hz' := mul_le_mul_of_nonneg_left h hy0
  have hi' := mul_le_mul_of_nonneg_left hshift hy0
  linarith only [htri, hz', hi', hsite, hrad, hy, ha]

private theorem input_from_samples (hS : IsRawField S) {f : RealTest}
    (hf : ∀ z ∉ box L, f (latticePoint (Speed.spacing x).val z) = 0)
    (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.input ν S p d j f x) (box L : Set Site) := by
  intro σ τ he
  let a := Speed.spacing x
  let g := componentTest (N := 2) j f
  have hs := (hS a).2
  have heq : S a σ g = S a τ g := by
    refine ((hs σ g).congr_fun ?_).unique (hs τ g)
    intro z
    by_cases hz : z ∈ box L
    · rw [he z hz]
    · have hzero : f (fun u => a.val * (z u : ℝ)) = 0 := hf z hz
      simp only [g, inner_componentTest (N := 2) j f, hzero, zero_mul]
  unfold Seed.input Observation.sample
  rw [heq]

private theorem shifted_vanishes (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    {u : Point 2} (hu : 1/4 < ‖u - Root.embed i‖) : Seed.shifted i ψ u = 0 := by
  rw [Seed.shifted, SchwartzMap.compSubConstCLM_apply]
  exact hψ _ hu.le

theorem input_descendant (hS : IsRawField S) (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    (hy : 4 * (width m : ℝ)^n ≤ Real.exp x) (hi : i ∈ box (radius m 0 n))
    (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.input ν S p d j (Seed.shifted i ψ) x)
      (box (radius m (roundedRadius (Real.exp x)) n) : Set Site) :=
  input_from_samples hS (fun _ hz => shifted_vanishes hψ (outside_descendant hy hi hz)) d j

theorem velocity_descendant (hS : IsRawField S) (hψ : ∀ u, 1/4 ≤ ‖u‖ → ψ u = 0)
    (hy : 4 * (width m : ℝ)^n ≤ Real.exp x) (hi : i ∈ box (radius m 0 n))
    (d : Spacing) (j : Fin 2) :
    DependsOn (Seed.velocity ν S p d j (Seed.shifted i ψ) x)
      (box (radius m (roundedRadius (Real.exp x)) n) : Set Site) := by
  have hclosed : IsClosed {u : Point 2 | ‖u - Root.embed i‖ ≤ 1/4} :=
    isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const
  have hs : tsupport ⇑(Seed.shifted i ψ) ⊆ {u | ‖u - Root.embed i‖ ≤ 1/4} := by
    refine closure_minimal ?_ hclosed
    intro u hu
    exact le_of_not_gt fun h => hu (shifted_vanishes hψ h)
  have hg (z : Site) (hz : z ∉ box (radius m (roundedRadius (Real.exp x)) n)) :
      generator (Seed.shifted i ψ) (latticePoint (Speed.spacing x).val z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      (outside_descendant hy hi hz).not_ge (hs (generator_tsupport _ h))
  intro σ τ he
  unfold Seed.velocity
  rw [input_descendant hS hψ hy hi d j he, input_from_samples hS hg d j he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
