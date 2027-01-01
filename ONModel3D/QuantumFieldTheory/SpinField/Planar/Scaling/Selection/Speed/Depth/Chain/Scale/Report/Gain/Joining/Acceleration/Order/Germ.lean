module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion

/-! A single neighborhood permits comparison of all support
readouts. The domain of parameters may include both inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow
open Acceleration.Bundle (Activity Sheet view)
open Support (Space)

open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000


variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z]
    {z : Z} (e : Bundle.Expansion F u r (q^2) E)

theorem represents {f : Z → ℝ × E} (hf : Tendsto f (𝓝 z) (𝓝 0)) :
    ∀ᶠ v in 𝓝 z, ∀ X : Finset Site, X.Nonempty →
      view F u r (q^2) X (e.series.run (f v).1 (f v).2) = (e.terms X).sum (f v) := by
  filter_upwards [hf.eventually (Metric.eball_mem_nhds 0 e.series.radius)] with v hv X hn
  refine e.evaluation hn _ _ ?_
  simpa only [Metric.mem_eball,edist_zero_right] using hv

omit [NormedSpace ℝ E] in
theorem pair_left : Tendsto (fun z : ℝ × E × E => (z.1,z.2.1)) (𝓝 0) (𝓝 0) :=
  (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto 0

omit [NormedSpace ℝ E] in
theorem pair_right : Tendsto (fun z : ℝ × E × E => (z.1,z.2.2)) (𝓝 0) (𝓝 0) :=
  (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto 0


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
