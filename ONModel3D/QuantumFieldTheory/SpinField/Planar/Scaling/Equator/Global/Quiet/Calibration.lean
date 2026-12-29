module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Angle

/-! Identify the pressure constant on a quiet window. Only a single
joint weight and a single time test are needed for the chosen
realization. No hypothesis concerns nonquiet limits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop

/-- Data of one comparison. The pole and the symmetric charges in the
vacuum limits are used again, unchanged, in the source terms. -/
structure Calibration (S : Finset Sweep.Site → ℝ) (t v : ℕ → ℝ) (f : ℝ) where
  η : ℝ × ℝ → ℝ
  weight : Weight η
  nonneg : 0 ≤ η
  support : tsupport η ⊆ patch
  T : ℝ
  n : ℕ
  positive : 0 < Ratio.mass T n
  J : ℝ → ℝ
  K : ℕ → ℕ → ℝ → ℝ
  transfer : Transfer S (Probe.distribution weight nonneg) T n t J K
  costs : Probe.Costs S (Probe.distribution weight nonneg) t T n
  aligned : Aligned (middle S (Probe.distribution weight nonneg) T n t)
    (fun i => Ratio.mass T n * (2 * v i))
  U : ℝ → ℝ → ℝ
  τ : Band.Response
  A : ℝ → ℝ
  C : ℝ → ℝ
  tube : Loop.Tube (coarse J η U τ) (entry K η τ) A C
  variation : ∀ᶠ u in atTop, Band.Variation η U τ u
  expansion : Expansion η U f

variable {S : Finset Sweep.Site → ℝ} {b f q : ℝ} {t v : ℕ → ℝ}

theorem Calibration.identify (h : Calibration S t v f) (hs : StripEntropy S b)
    (hv : Tendsto v atTop (𝓝 q)) : q = -f := by
  obtain ⟨hi, hl⟩ := h.transfer.vacuum_limit hs h.support h.costs h.positive h.aligned hv
  have hφ := latitude_limit h.weight hi hl h.expansion h.variation
  exact h.tube.value h.weight hφ (h.expansion.add_const h.weight q)

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X}
  {M : ℕ → ℝ → ℝ} {T L : ℕ → ℝ} {F : X → ℝ}

/-- It suffices to perform the physical measurement on a subsequence
of each quiet realization, with strictly increasing angle indices. -/
theorem of_calibration (hs : StripEntropy S b) (hL : Tendsto L atTop atTop)
    (h : ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (P : X) (q : ℝ),
      StrictMono k → Tendsto t atTop atTop →
      (∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ t i) →
      Window.Flat (M ∘ k) (L ∘ k) t q → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∃ j : ℕ → ℕ, StrictMono j ∧
        Nonempty (Calibration S (t ∘ j) (fun i => M (k (j i)) (t (j i))) (F P))) :
    Equator.Quiet Y M T L (centres Y M T L) (-F) := by
  intro k t P q hk htt hl hw hP
  refine ⟨⟨k, t, q, hk, htt, hl, hw, hP⟩, ?_⟩
  have hv : Tendsto (fun i => M (k i) (t i)) atTop (𝓝 q) := by
    refine hw.tendsto (u := t) ?_
    filter_upwards [(hL.comp hk).eventually_ge_atTop 0] with i hi
    simpa only [sub_self, abs_zero] using hi
  obtain ⟨a, ha, hka⟩ := strictMono_subseq_of_tendsto_atTop hk
  have ha' := ha.tendsto_atTop
  obtain ⟨j, hj, ⟨d⟩⟩ := h (k ∘ a) (t ∘ a) P q hka (htt.comp ha')
    (ha'.eventually hl) (hw.comp ha') (hP.comp ha')
  exact (d.identify hs ((hv.comp ha').comp hj.tendsto_atTop)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
