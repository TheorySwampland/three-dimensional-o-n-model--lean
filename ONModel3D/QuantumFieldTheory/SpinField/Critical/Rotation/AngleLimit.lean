module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleCompatibility

/-! Local uniform convergence on the open vertical strip follows
from the real strong limit and contractivity, applied near the real part
of each point of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set Filter
open scoped Topology

namespace AngleGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {r : ℝ} {V : ℝ → H}

def bandLimit (hA : IsSelfAdjoint A) (V : ℝ → H) (z : ℂ) :=
  limUnder atTop (fun n => bandCurve hA V n z)

namespace BandData

variable {hA : IsSelfAdjoint A} (h : BandData hA r V)
include h

theorem limit {z : ℂ} (hz : z ∈ strip r) :
    Tendsto (fun n => bandCurve hA V n z) atTop (𝓝 (bandLimit hA V z)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (project_limit hA (V z.re)).cauchySeq ε hε
  exact ⟨N,fun m hm n hn => (h.dist_eq n m hz).trans_lt (hN m hm n hn)⟩

theorem error (m : ℕ) {z : ℂ} (hz : z ∈ strip r) :
    dist (bandLimit hA V z) (bandCurve hA V m z) = dist (V z.re) (project hA m (V z.re)) := by
  apply tendsto_nhds_unique ((h.limit hz).dist tendsto_const_nhds)
  exact ((project_limit hA (V z.re)).dist tendsto_const_nhds).congr
    (fun n => (h.dist_eq m n hz).symm)

theorem uniform : TendstoLocallyUniformlyOn (bandCurve hA V) (bandLimit hA V) atTop (strip r) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  have he : 0 < ε/3 := by positivity
  have hc : ContinuousAt (fun w : ℂ => V w.re) z :=
    (h.continuous.continuousAt (isOpen_Ioo.mem_nhds hz)).comp Complex.continuous_re.continuousAt
  let U := strip r ∩ {w : ℂ | dist (V w.re) (V z.re) < ε/3}
  refine ⟨U,inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (Metric.tendsto_nhds.mp hc _ he)),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (project_limit hA (V z.re)) _ he] with n hn
  intro w hw
  have hw' : dist (V w.re) (V z.re) < ε/3 := hw.2
  have hb : dist (project hA n (V z.re)) (project hA n (V w.re)) < ε/3 := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at hw'
    exact (project_le hA n _).trans_lt hw'
  rw [h.error n hw.1]
  rw [dist_comm] at hn
  exact (dist_triangle4 _ (V z.re) (project hA n (V z.re)) _).trans_lt (by linarith)

theorem differentiable : DifferentiableOn ℂ (bandLimit hA V) (strip r) :=
  h.uniform.differentiableOn (Eventually.of_forall fun n =>
    (bandCurve_diff hA V n).differentiableOn) (strip_open r)

theorem real {a : ℝ} (ha : a ∈ Ioo (-r) r) : bandLimit hA V a = V a :=
  tendsto_nhds_unique (h.limit (show (a:ℂ) ∈ strip r from ha))
    ((project_limit hA (V a)).congr fun m => (h.trace m a ha).symm)

theorem norm {z : ℂ} (hz : z ∈ strip r) : ‖bandLimit hA V z‖ = ‖V z.re‖ := by
  apply tendsto_nhds_unique (h.limit hz).norm
  apply (project_limit hA (V z.re)).norm.congr
  intro m
  rw [bandCurve_norm,h.trace m z.re hz]

end BandData
end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
