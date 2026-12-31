module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The patch converges against every continuous function. Weights
are sampled at the lattice centers and divided by the probe mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical Filter
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match.Pack (Probe)
open Division (center)
open scoped Classical Topology

variable {ψ f : RealTest} {Q : FieldLaw 2} {M : ℕ} {g : Point 2 → ℝ}

theorem paired (hψ : Probe Q ψ) (hg : Continuous g) (M n : ℕ) (f : RealTest) :
    (∫ x, patch M n ψ f x * g x) =
      ∑ i ∈ sites M n f, (f (center n i)/mass ψ) * ∫ x, cell ψ n i x * g x := by
  simp_rw [patch_apply,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (cell_mul hψ hg n i).const_mul _)]
  simp only [integral_const_mul]

theorem quadrature (hψ : Probe Q ψ) (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ))
    (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, |(∫ x, patch M n ψ f x * g x) -
      ∑ i ∈ sites M n f, volumeAt n * (f (center n i) * g (center n i))| ≤
      (∑ i ∈ sites M n f, volumeAt n * |f (center n i)|) * ε := by
  have hp := mass_pos hψ
  filter_upwards [variation hψ hf hg he] with n hn
  rw [paired hψ hg,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have h₀ : volumeAt n * (f (center n i) * g (center n i)) =
      f (center n i)/mass ψ * (volumeAt n * mass ψ * g (center n i)) := by
    field_simp
  rw [h₀,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hn i hi) (abs_nonneg _)).trans_eq ?_
  rw [abs_div,abs_of_pos hp]
  field_simp

theorem riemann (hψ : Probe Q ψ) (hs : HasCompactSupport ⇑f)
    (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ)) (hg : Continuous g) :
    Tendsto (fun n => ∫ x, patch M n ψ f x * g x) atTop (𝓝 (∫ x, f x * g x)) := by
  let B := 1 + ∫ x, |f x|
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (integral_nonneg fun x => abs_nonneg _)
  have hh := sample hf f.continuous.abs
    (hs.comp_left (g := abs) abs_zero) (fun x hx => by rw [hx,abs_zero])
  have hv := hh.eventually (gt_mem_nhds (show (∫ x, |f x|) < B from
    lt_add_of_pos_left _ one_pos))
  have ht := sample (g := fun x => f x * g x) hf (f.continuous.mul hg) (hs.mul_right (f' := g))
    (fun x hx => by simp only [hx,zero_mul])
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := div_pos (half_pos hε) hB
  filter_upwards [hv,quadrature hψ hf hg he,Metric.tendsto_nhds.mp ht _ (half_pos hε)]
    with n hn ha hb
  refine (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add ?_ hb) (add_halves ε))
  rw [Real.dist_eq]
  exact ha.trans_lt ((mul_lt_mul_of_pos_right hn he).trans_eq
    (mul_div_cancel₀ _ hB.ne'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
