module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Cap.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A fixed-width family approaching unit cap mass determines the central limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}

open Equator.Quiet.Sphere.Probe (mean)
open Equator.Quiet.Sphere.Probe.Box (weights axial axial_eq axial_limit)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Grid (loc coeff)
variable {Ω : Finset Site} {L : ℝ}


theorem shrinking {f : ℕ → ℝ} {z : ℝ} {m : ℝ → ℝ}
    (hm : Tendsto m atTop (𝓝 1)) (K : ℝ)
    (h : ∀ᶠ L in atTop, ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 (z / m L)) ∧
      ∀ᶠ i in atTop, |v i - f i| ≤ K * (2/L)) :
    Tendsto f atTop (𝓝 z) := by
  have hm' : Tendsto (fun L => z / m L) atTop (𝓝 z) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := z)).div hm one_ne_zero
  have hcost : Tendsto (fun L : ℝ => K * (2/L)) atTop (𝓝 0) := by
    have hz : Tendsto (fun L : ℝ => 2/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using hz.const_mul K
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨L,⟨v,hv,he⟩,hp,hq⟩ :=
    (h.and ((Metric.tendsto_nhds.mp hm' _ h₀).and (hcost.eventually (gt_mem_nhds h₀)))).exists
  filter_upwards [he,Metric.tendsto_nhds.mp hv _ h₀] with i hi hj
  have ht := dist_triangle (f i) (v i) z
  rw [dist_comm (f i) (v i),Real.dist_eq (v i) (f i)] at ht
  linarith only [ht,dist_triangle (v i) (z/m L) z,hi,hp,hq,hj]

theorem normalize {z a b c v k : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hc : |c| ≤ B) (he : |a-b*z| ≤ b*k) :
    |c*(a/v)/(b/v)-c*z| ≤ B*k := by
  have ht : |a/b-z| ≤ k := by
    rw [show a/b-z = (a-b*z)/b by field_simp,abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm k]
    exact he
  rw [mul_div_assoc,div_div_div_cancel_right₀ hv.ne',← mul_sub,abs_mul]
  exact mul_le_mul hc ht (abs_nonneg _) ((abs_nonneg c).trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap
end
