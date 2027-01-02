module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Center
import Mathlib.Tactic.Positivity

/-! A common constant for all orders and all displaced zero-order inverses, obtained before choosing the exponential margin on higher coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit sample_origin)
open Meet.Resolvent (Sequence)
open Meet.Graph (Entries)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

include H in
theorem initial (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hF : F.Paid N F.bound)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) (B : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s → ∀ n (x : X),
      let A := bridgeMatrix F (Read.word o u R p s n x a) 0
      A * Arm.inverse A = 1 ∧ Entries realNorm ((Arm.inverse A).map (coeff 0)) K := by
  let A (z : ℕ × ℤ) := rawGram F (Read.atTime o u R p z.1 0 0 z.2)
  let K := ∑ i, ∑ j, (|Flow.entry i j ((rawGram F V)⁻¹ʳ)| + 1)
  have hi : AnalyticAt ℝ _root_.Ring.inverse (rawGram F V) := by
    obtain ⟨a,ha⟩ := gram_unit H hF
    exact ha ▸ analyticAt_inverse a
  have h := gram_limit H u R hw hJ ho B
  have ht : Tendsto (fun z => (A z)⁻¹ʳ) (around l w B) (𝓝 ((rawGram F V)⁻¹ʳ)) :=
    hi.continuousAt.tendsto.comp h
  have hu := h.eventually (Units.isOpen.mem_nhds (gram_unit H hF))
  have hh : ∀ᶠ z in around l w B, ∀ i j, |Flow.entry i j ((A z)⁻¹ʳ)| ≤ K := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc := ((Flow.entry i j).continuous.continuousAt.tendsto.comp ht).abs
    apply hc.eventually (ge_mem_nhds ?_)
    exact lt_of_lt_of_le (lt_add_one _) ((single_le_sum
      (f := fun r => |Flow.entry i r ((rawGram F V)⁻¹ʳ)| + 1) (fun _ _ => by positivity)
      (mem_univ j)).trans (single_le_sum (f := fun r => ∑ c,
        (|Flow.entry r c ((rawGram F V)⁻¹ʳ)| + 1)) (fun _ _ => by positivity) (mem_univ i)))
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [around_iff.mp hh,around_iff.mp hu] with s hs h₀ a ha n x
  obtain ⟨he,hf⟩ := exact_inverse o u R p s n x a (h₀ a ha)
  refine ⟨he,?_⟩
  intro i j
  rw [Matrix.map_apply,realNorm_eq,hf,Reconcile.Projection.capture,Matrix.of_apply,
    Reconcile.Projection.coeff_jet,jetValue,iteratedFDeriv_zero_apply,chart_zero]
  simpa only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,A] using hs a ha i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
