module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Joint extraction along integer lengths. Both laws use the same
critical probe multiplier, including when the heated state varies. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

/-- A row may have arbitrary temperatures on a discarded finite prefix. -/
theorem heated_subseq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {a : ℕ → Spacing} (ha : Vanishing a) {b : ℕ → ℝ}
    (hb : ∀ᶠ j in atTop, b j ∈ Set.Ioc 0 betaChi) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧ HasFieldLimit atTop
      (fun i => law (XY.freeState (b (k i))) S (probeUnit ν S p) (a (k i))) P := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hb
  let f (j : ℕ) := j + J
  have hf : StrictMono f := strictMono_id.add_const J
  have hβ (j : ℕ) : b (f j) ∈ Set.Ioc 0 betaChi := hJ _ (Nat.le_add_left _ _)
  have hi (j : ℕ) := Mesh.planar_input (hβ j).1
    ((hβ j).2.trans NonGaussian.Threshold.betaChi_le_critical)
  have hdom (j : ℕ) (x : Site) : spinTwoPoint (XY.freeState (b (f j))) x ≤ spinTwoPoint ν x := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact PhaseDiagram.Threshold.free_twoPoint_mono (hβ j).1.le (hβ j).2 x
  obtain ⟨k, P, hk, hl⟩ := dominated_subseq hν hS hp hi hdom (ha.subseq hf)
  exact ⟨f ∘ k, P, hf.comp hk, hl⟩

/-- Critical and heated joint moment limits on the same sequence. -/
structure HeatedLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (Q P : FieldLaw 2) : Prop where
  strict : StrictMono u
  pos : ∀ i, 0 < u i
  critical : HasFieldLimit atTop
    (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (pos i))) Q
  heated : HasFieldLimit atTop (fun i =>
    law (XY.freeState (temperature betaChi T (u i) q)) S (probeUnit ν S p)
      (reciprocal (u i) (pos i))) P

theorem HeatedLimit.cluster (h : HeatedLimit ν S p T q u Q P) : Q ∈ clusterLaws ν S p :=
  ⟨_, vanishing_reciprocal h.strict h.pos, h.critical.1⟩

/-- The heated field can be extracted after fixing the critical cluster
point. This preserves all mixed moments of the critical limit. -/
theorem joint_subseq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hu : StrictMono u) (hup : ∀ i, 0 < u i)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hup i))) Q) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧ HeatedLimit ν S p T q (u ∘ k) Q P := by
  have hb := hu.tendsto_atTop.eventually
    (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq)
  obtain ⟨k, P, hk, hP⟩ := heated_subseq hν hS hp (vanishing_reciprocal hu hup)
    (b := fun i => temperature betaChi T (u i) q) (hb.mono fun _ h => Set.Ioo_subset_Ioc_self h)
  refine ⟨k, P, hk, hu.comp hk, fun j => hup (k j), ⟨hc.1.comp hk.tendsto_atTop, ?_⟩, hP⟩
  intro n f
  obtain ⟨hi, hj, ht⟩ := hc.2 n f
  exact ⟨hi, fun j => hj (k j), ht.comp hk.tendsto_atTop⟩

/-- Failure of the unit-dose lower bound produces a common realizing
sequence for both limits, still with vanishing rate. -/
theorem exists_heated_of_not_positive (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hT : Tendsto T atTop atTop)
    (hneg : ¬ Positive betaChi T m) :
    ∃ (u : ℕ → ℕ) (Q P : FieldLaw 2), HeatedLimit ν S p T 1 u Q P ∧
      Tendsto (fun i => rate betaChi T m (u i) 1) atTop (𝓝 0) := by
  obtain ⟨u, hup, Q, hu, _, hc, hz⟩ := exists_probe_of_not_positive hν hS hp hT hneg
  obtain ⟨k, P, hk, hl⟩ := joint_subseq hν hS hp hT zero_lt_one hu hup hc
  exact ⟨u ∘ k, Q, P, hl, hz.comp hk.tendsto_atTop⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
