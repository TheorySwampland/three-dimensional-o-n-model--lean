module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Limit

/-! Positive sensors with private channels supply the exact joint and coarse tables, even at an entrywise limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open MeasureTheory Finset Filter StatisticalMechanics Reference
open Recovery.Letter (Sensor)
open Carrier.Tier (coarse duo)
open UniqueCFT.Report (Law)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSingletonClass A] {L : ℕ} {S : Finset Site}

abbrev signalLaw (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) : Letters A :=
  (Carrier.reader P).draw ν

variable (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L)

theorem signal_entries (S : Finset Site) (x : Pattern A S) :
    entries (signalLaw ν P) S x = ∫ σ, ∏ i : ↥S, (P.read σ i.val).mass (x i) ∂ν.toMeasure :=
  Reference.Sensor.draw_entries (Carrier.reader P) ν S x

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem signal_integrable (x : Pattern A S) :
    Integrable (fun σ => ∏ i : ↥S, (P.read σ i.val).mass (x i)) ν.toMeasure := by
  refine (integrable_const (μ := ν.toMeasure) (1:ℝ)).mono'
    (Finset.measurable_prod _ fun i _ => P.measurable i.val (x i)).aestronglyMeasurable ?_
  refine ae_of_all _ fun σ => ?_
  rw [Real.norm_of_nonneg (prod_nonneg fun _ _ => (Law.positive ..).le)]
  exact (Law.array fun i : ↥S => P.read σ i.val).le_one x

theorem strict_signal : Strict (signalLaw ν P) := by
  intro S y
  have hp (σ) : 0 < ∏ i : ↥S, (P.read σ i.val).mass (y i) :=
    prod_pos fun _ _ => Law.positive ..
  rw [signal_entries,integral_pos_iff_support_of_nonneg (fun σ => (hp σ).le)
    (signal_integrable ν P y)]
  have he : Function.support (fun σ => ∏ i : ↥S, (P.read σ i.val).mass (y i)) = Set.univ :=
    Set.eq_univ_of_forall fun σ => (hp σ).ne'
  rw [he,measure_univ]
  exact one_pos

variable [MeasurableSpace B] [MeasurableSingletonClass B] (K : A → Law B)

theorem signal_link : Link K (signalLaw ν P) (signalLaw ν (duo P K)) (signalLaw ν (coarse P K)) := by
  constructor
  · funext S z
    rw [signal_entries,together,signal_entries]
    change (∫ σ, ∏ i : ↥S, ((P.read σ i.val).mass (z i).1 * (K (z i).1).mass (z i).2)
      ∂ν.toMeasure) = _
    simp_rw [prod_mul_distrib]
    exact integral_mul_const _ _
  funext S y
  let W (x : Pattern A S) := ∏ i, (K (x i)).mass (y i)
  have he (σ : Ω) : (∏ i : ↥S, ((coarse P K).read σ i.val).mass (y i)) =
      ∑ x : Pattern A S, (∏ i, (P.read σ i.val).mass (x i))*W x := by
    change (∏ i : ↥S, ∑ a, (P.read σ i.val).mass a * (K a).mass (y i)) = _
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun _ _ => prod_mul_distrib
  rw [signal_entries,outputTable]
  simp_rw [he]
  rw [integral_finsetSum _ fun x _ => (signal_integrable ν P x).mul_const (W x)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_mul_const,signal_entries]

variable {ι : Type} {l : Filter ι} [l.NeBot] {ν} {r : ι → ℕ}
    {U : ∀ i, Sensor A 0 (r i)} {p : Letters A}

/-- The limiting private randomization is independent of the approximating radii. -/
theorem Approaches.link (h : Approaches l (fun i => signalLaw ν (U i)) p) (K : A → Law B) :
    ∃ (z : Letters (A × B)) (q : Letters B), Link K p z q ∧
      Approaches l (fun i => signalLaw ν (duo (U i) K)) z ∧
      Approaches l (fun i => signalLaw ν (coarse (U i) K)) q := by
  have hd : ∀ S y, Tendsto (fun i => entries (signalLaw ν (duo (U i) K)) S y) l
      (𝓝 (together p K S y)) := by
    intro S y
    have he (i : ι) := (signal_link ν (U i) K).both
    simp_rw [he,together]
    exact (h S _).mul_const _
  have hc : ∀ S y, Tendsto (fun i => entries (signalLaw ν (coarse (U i) K)) S y) l
      (𝓝 (outputTable p K S y)) := by
    intro S y
    have he (i : ι) := (signal_link ν (U i) K).output
    simp_rw [he,outputTable]
    exact tendsto_finsetSum _ fun x _ => (h S x).mul_const _
  obtain ⟨z,hz,hz'⟩ := realizes_limit hd
  obtain ⟨q,hq,hq'⟩ := realizes_limit hc
  exact ⟨z,q,⟨hz,hq⟩,hz',hq'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
