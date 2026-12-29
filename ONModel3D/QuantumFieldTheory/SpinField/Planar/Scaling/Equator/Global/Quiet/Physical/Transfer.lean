module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sample

/-! Joint passage to the same physical vacuum for the pole and every
fixed-mesh entry. The ratio distribution is the actual pushforward
of the latitude weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Plane (entropy)
open Loop (Weight patch)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {P : Net H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {η : ℝ × ℝ → ℝ} {T : ℝ} {n : ℕ}

theorem Observation.pole_test (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch)
    (hT : 0 ≤ T) (hp : 0 < Loop.Ratio.mass T n) :
    let ρ := Loop.Probe.distribution hw hn
    Integrable (poleValue Ω (planeNet P)) ρ.toMeasure ∧
      Tendsto (fun i => Loop.Probe.test ρ T n (t i) (Loop.Ratio.pole (entropy ν)))
        atTop (𝓝 (Loop.Ratio.mass T n * ∫ κ, poleValue Ω (planeNet P) κ ∂ρ.toMeasure)) := by
  have hρ := Chart.label hw hn hs
  have hρ' := hρ.mono fun κ h => show κ ∈ Ioo (1/2:ℝ) 2 from
    ⟨lt_trans (by norm_num) h.1,h.2⟩
  have hc : ∀ᵐ κ ∂(Loop.Probe.distribution hw hn).toMeasure,
      κ ∈ Ioo (1:ℝ) 2 → ContinuousAt (ring Ω (planeNet P)) κ := by
    apply label_ae hw hn hs
    exact (ring_exceptional q.unit q.planar q.exterior).mono fun _ h => not_imp.mp h
  obtain ⟨C,hC⟩ := pole_price q.state
  refine test_limit hρ hT hp (fun _ => Quiet.pole_cost _ hρ') hC ?_
  filter_upwards [hρ,hc,label_ae hw hn hs (exceptional Ω (planeNet P) north south),
    label_ae hw hn hs (label_exceptional Ω (planeNet P) Physical.outer inner)]
    with κ hκ h₁ h₂ h₃ u
  exact (q.pole_limit hκ h₂ (h₁ hκ) h₃ u).2

theorem Observation.transfer (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch)
    (hT : 0 ≤ T) (hp : 0 < Loop.Ratio.mass T n) :
    Transfer (entropy ν) (Loop.Probe.distribution hw hn) T n t
      (poleValue Ω (planeNet P)) (increment Ω (planeNet P)) := by
  obtain ⟨ha,hb⟩ := q.pole_test hw hn hs hT hp
  refine ⟨ha,?_,hb,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with m hm k hk ht
    exact (q.increment_test hw hn hs hT hp hm hk ht).1
  filter_upwards [eventually_gt_atTop 0] with m hm k hk ht
  exact (q.increment_test hw hn hs hT hp hm hk ht).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
