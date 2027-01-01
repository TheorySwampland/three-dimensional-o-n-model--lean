module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Window
import Mathlib.Tactic.Positivity

/-! The full raw decoder is measurable from the open pixel. Interior approximation removes shared faces without changing its law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory Critical Reference
open Filter
open scoped Classical Topology
open QFTInfra.Foundation (Point)
open Translation.Placement (Decoder Index tests finer ancestor evaluation factor Outer)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Recovery.Strong.Magnetic (info)
open Recovery.Smooth.Exterior.Ball (values)

variable {B C : Type} [Fintype B] [Fintype C] {m n k N : ℕ} {z : Site}
    {O : Set (Point 2)} {μ : FieldLaw 2} {Z : Finset Site} {R : Reader C}
    {Δ : ℝ} {p : Decoder Index B} {d : Outer μ R k N Z}

theorem insidePixel_compact (m n : ℕ) (z : Site) (i : Index) {r : Spacing} (hr : 1 < r.val) :
    HasCompactSupport ⇑(insidePixel m n z i r) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 ((1/2 + ‖embed z‖) / (width m:ℝ)^n)) ?_
  intro x hx
  have he : ‖(width m:ℝ)^n • x - embed z‖ ≤ 1/2 :=
    (show ‖(width m:ℝ)^n • x - embed z‖ < 1/2 from
      insidePixel_support m n z i hr (subset_tsupport _ hx)).le
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (by positivity),mul_comm,
    ← Real.norm_of_nonneg (pow_nonneg hw.le n),← norm_smul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)

theorem pixel_evaluate (i : Index) (h : openPixel m n z ⊆ O) :
    Measurable[info O] fun ω : Field 2 => ω (pixelTest m n z i) := by
  let r : ℕ → Spacing := fun j => ⟨1 + 1 / ((j:ℝ)+1),by change (0:ℝ) < _; positivity⟩
  have hr (j) : 1 < (r j).val := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun j => (r j).val) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hc := ((Dilation.pull (wide m)).continuous.iterate n).comp (Reference.translate z).continuous
  have he : Tendsto (fun j => insidePixel m n z i (r j)) atTop (𝓝 (pixelTest m n z i)) :=
    (hc.tendsto _).comp (vector_pull (fun j => (hr j).le) ht i.val)
  let : MeasurableSpace (Field 2) := info O
  exact measurable_of_tendsto_metrizable
    (fun j => Recovery.Strong.Magnetic.evaluate (insidePixel_compact m n z i (hr j))
      ((insidePixel_support m n z i (hr j)).trans h))
    (tendsto_pi_nhds.mpr fun ω => (ω.continuous.tendsto _).comp he)

theorem pixel_interior (hz : ancestor m n z ∈ box N) (h : openPixel m n z ⊆ O) (b : B) :
    Measurable[info O] fun ω => ((finer Δ m n d p).read ω z).mass b := by
  let : MeasurableSpace (Field 2) := info O
  have hn : ¬ (ancestor m n z ∈ Z ∧ ancestor m n z ∉ box N) := fun h => h.2 hz
  simp only [finer,dite_eq_right hn]
  refine (p.measurable b).comp (show Measurable (fun ω : Field 2 =>
    values tests (((D Δ m)^[n] ω).comp (Reference.translate z))) from ?_)
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun ω : Field 2 => ((D Δ m)^[n] ω) (Reference.translate z i.val))
  simp only [pixel_record]
  exact measurable_const.mul (pixel_evaluate i h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
