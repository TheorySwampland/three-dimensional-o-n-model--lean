module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The logarithm of the rescaled probe variance and its additive
increments on the cluster set. A signed slope treats both extrema. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r c z B : ℝ}

def offset (p : RealTest) (c z t : ℝ) (μ : FieldLaw 2) : ℝ :=
  c * (3 * t + 2 * Real.log (gain p (spacing t) μ)) - z * t

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (c z t : ℝ) : ℝ :=
  c * (3 * t + 2 * Real.log (probeNorm ν S p (spacing t))) - z * t

theorem offset_add (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (c z : ℝ) (μ : FieldLaw 2) (hμ : μ ∈ clusterLaws ν S p) (t u : ℝ) :
    offset p c z (t + u) μ =
      offset p c z t μ + offset p c z u (timeAct p t μ) := by
  have he : spacing (t + u) = Dilation.mesh (spacing u) (spacing t) := by
    apply Subtype.ext
    simp only [spacing, Dilation.mesh, neg_add, Real.exp_add, mul_comm]
  have h₀ := gain_pos hp (cluster_unit hν hS hp hμ).1 (spacing t)
  have h₁ := gain_pos hp (cluster_unit hν hS hp (timeAct_mem hν hS hp hμ t)).1 (spacing u)
  unfold timeAct at h₁
  unfold offset timeAct
  rw [he, gain_mul hν hS hp hμ, Real.log_mul h₁.ne' h₀.ne']
  ring

theorem value_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (c z : ℝ) :
    Moving (law ν S (probeUnit ν S p) ∘ spacing) (value ν S p c z) (offset p c z) := by
  intro t u μ s ht hY hu
  have hμ := ((probe_trajectory hν hS hp).mem μ).mpr ⟨t, ht, hY⟩
  have hq := (timeAct_limit hν hS hp ht hY hu).2
  have hg := gain_pos hp (cluster_unit hν hS hp hμ).1 (spacing s)
  have hlog := hq.log hg.ne'
  refine ((((hu.const_mul 3).add (hlog.const_mul 2)).const_mul c).sub
    (hu.const_mul z)).congr' ?_
  filter_upwards [hq.eventually_const_lt hg] with j hj
  obtain ⟨h₀, h₁⟩ := div_ne_zero_iff.mp hj.ne'
  unfold value
  rw [Real.log_div h₀ h₁]
  ring

theorem value_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) (hb : B < z)
    (hf : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), c * (3 - 2 * dimension p μ) ≤ B) :
    ∃ L : ℝ, ∀ᶠ t in atTop, ∀ s ≥ t, value ν S p c z s - value ν S p c z t ≤ L := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hc : ContinuousOn (offset p c z r) (clusterLaws ν S p) := by
    have hg := (continuousOn_gain hν hS hp (spacing r)).log fun μ hμ =>
      (gain_pos hp (cluster_unit hν hS hp hμ).1 _).ne'
    exact (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul hg))).sub continuousOn_const
  have hfixed (μ : FieldLaw 2) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p)) :
      offset p c z r μ ≤ (B - z) * r := by
    have hd := (scales_iff hν hS hp hμ).mpr rfl
    rw [offset, gain_eq_rpow hν hS hp hμ.1 hd, Real.log_rpow (spacing r).property,
      show Real.log (spacing r).val = -r from Real.log_exp _]
    linarith only [mul_le_mul_of_nonneg_right (hf μ hμ) a.pos.le]
  obtain ⟨T, hT, hg⟩ := (probe_evolution hν hS hp hi hu).common_negative
    (clusterLaws_compact hν hS hp) a hc (offset_add hν hS hp c z)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hb) a.pos) hfixed
  exact bounded_increase (probe_trajectory hν hS hp) (value_moving hν hS hp c z) hT hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log
end
