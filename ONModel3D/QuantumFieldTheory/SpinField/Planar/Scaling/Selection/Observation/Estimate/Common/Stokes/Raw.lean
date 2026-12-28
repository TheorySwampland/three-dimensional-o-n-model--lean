module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Intensity

/-! In the units of the prediction wall the unaveraged tensor and
the measured tensor differ by a uniformly bounded amount. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter
open Mesh (depth Parameters)
open Mesh.Grid (entryPrice entryPrice_pos)
open Equator.Peak.Wall (terminal)
open Speed (error)

variable {ν : Mesh.Grid.Law} {α κ ξ σ A : ℝ} {k : ℕ}

theorem raw_close (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let L := predictionRadius ξ σ t
      let U := Mesh.Grid.Net.reading W ν H k
      ∀ i j : Fin 3,
        (L:ℝ)^3 * prediction (fun ω => Mesh.sample U (reportScale α κ) A n ω i j) L ≤
        (L:ℝ)^3 * prediction (fun ω => Change.reading U (reportScale α κ) A n ω i j) L + 1 := by
  obtain ⟨C,hC,h⟩ := transfer_raw hν
  let D := entryPrice W k 2
  have hD : 0 < D := entryPrice_pos W hk 2
  have he := negligible hp hξ hδ zero_lt_one
    (show 0 < C * (103^4 + 1) * D * 128 by positivity) A 28 (-(2*σ)) 0
  filter_upwards [he,scale hp hA,radius_bounds hξ hξ₁ hσ,
    ample hp hA hξ hξ₁ hσ hδ (by norm_num : 1 ≤ 32),
    (report_tendsto hp hA).eventually h] with t ht s hr ha htr
  intro n L U i j
  let u := reportScale α κ n
  have hu : 0 < u := s.spacing
  have hu' : u ≤ 1 := Mesh.reportScale_le_one ..
  have hM : 0 < depth A u := zero_lt_one.trans_le s.depth
  let l := Change.radius (reportScale α κ) n
  have hl : l ≤ reportBox n A u := Change.radius_le (g := reportScale α κ)
    s.depth hu hu' (by norm_num : (1:ℝ) ≤ 102)
  have hv := Change.net_translates hν W H hk s.length s.depth
  have hL : 2 * (16*reportBox n A u) ≤ L := by rw [← mul_assoc]; exact ha
  have hl' : (l:ℝ) ≤ n*u^8 := Nat.floor_le (by positivity)
  have hx := scaled_transfer s hu' hD hC ((by norm_num : 1 ≤ 2).trans hr.1) hr.2.1
    hl' (htr hv hl hL i j)
  refine hx.trans (add_le_add le_rfl ?_)
  simp only [Real.rpow_one,Real.rpow_zero,Real.rpow_ofNat] at ht
  rw [mul_assoc (C * (103^4 + 1) * D) 128] at ht
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2.2
    (by positivity)) (by positivity : 0 ≤ u * depth A u ^ 28)).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
