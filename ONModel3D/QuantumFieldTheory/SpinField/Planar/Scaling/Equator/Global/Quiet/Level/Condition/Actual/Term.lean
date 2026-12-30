module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Window

/-! The upper half of a sampled compact field. Its time-zero values
enter with factor one half. At fixed spacing the observable is already
constant along all sufficiently large boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Filter MeasureTheory Critical StatisticalMechanics
open Equator.Prior.Volume (Config reflect continuous_reflect)
open QFTInfra.Foundation (Point)
open scoped Topology

variable (z : Collision.UnitFn) (a : Spacing) {H : Point 2 → ℝ}

def sampled (H : Point 2 → ℝ) (n : ℕ) : Amplitude.Mirror n :=
  ⟨Mesh.sample z a H n,Mesh.sample_fold z a H n⟩

def term (H : Point 2 → ℝ) (i : Site) :=
  let b := H (Mesh.location a i) * Mesh.dose z a
  if 0 < i 0 then b else if i 0 = 0 then b/2 else 0

def source (H : Point 2 → ℝ) (σ : Config) := ∑' i, term z a H i * (σ i).val 0

theorem half_sum (H : Point 2 → ℝ) (n : ℕ) (σ : Config) :
    half (sampled z a H n) σ = ∑ i ∈ box n, term z a H i * (σ i).val 0 := by
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Amplitude.field,sampled,Cut.extend,dite_eq_left hi,Mesh.sample_apply,term]

theorem term_support (hH : HasCompactSupport H) :
    ∀ᶠ n in atTop, ∀ i ∉ box n, term z a H i = 0 := by
  obtain ⟨R,hR,hr⟩ := hH.isCompact.isBounded.subset_closedBall_lt 0 0
  filter_upwards [eventually_subset_box (move 0 (box (Thermal.Reheat.distance a R)))] with n hn i hi
  have he : H (Mesh.location a i) = 0 := by
    by_contra h
    apply hi
    apply hn
    rw [Mesh.mem_distance hR.le,← Mesh.norm_location]
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      hr (subset_tsupport H (show Mesh.location a i ∈ Function.support H from h))
  simp [term,he]

theorem half_eventually (hH : HasCompactSupport H) :
    ∀ᶠ n in atTop, half (sampled z a H n) = source z a H := by
  filter_upwards [term_support z a hH] with n hn
  funext σ
  rw [half_sum,source,tsum_eq_sum (s := box n) fun i hi => by rw [hn i hi,zero_mul]]

theorem continuous_source (hH : HasCompactSupport H) : Continuous (source z a H) := by
  obtain ⟨n,hn⟩ := (half_eventually z a hH).exists
  exact hn ▸ continuous_half _

def normalizer (ν : ProbabilityMeasure Config) (H : Point 2 → ℝ) :=
  √(∫ σ, Real.exp (source z a H σ + source z a H (reflect σ)) ∂ν.toMeasure)

theorem normalizer_pos (ν : ProbabilityMeasure Config) (hH : HasCompactSupport H) :
    0 < normalizer z a ν H := by
  have hc := continuous_source z a hH
  have hi := Equator.Prior.Volume.integrable (hc.add (hc.comp continuous_reflect)).rexp ν.toMeasure
  apply Real.sqrt_pos.mpr
  refine (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr ?_
  simp [Function.support,Real.exp_ne_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
end
