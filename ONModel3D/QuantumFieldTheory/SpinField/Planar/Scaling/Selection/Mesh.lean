module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Selection in a fixed probe unit. A comparison of observations at
nearby spacings first places the chosen cluster law on the discrete mesh.
After the first exit argument, the same comparison identifies every
cluster law along arbitrary positive spacings. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {a : ℕ → Spacing} {Q : FieldLaw 2}

/-- Weak convergence in the probe unit on any vanishing sequence implies
mixed moment convergence along that very sequence. -/
theorem probe_limit_of_tendsto (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (ht : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q)) :
    HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a j)) Q := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have extract (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) :
      ∃ k : ℕ → ℕ, HasFieldLimit atTop
        (fun j => law ν S (probeUnit ν S p) (a (b (k j)))) Q := by
    have hv : Vanishing (a ∘ b) := ha.comp hb
    obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp hv
    have he : P = Q := tendsto_nhds_unique hl.1 (ht.comp (hb.comp hk.tendsto_atTop))
    exact ⟨k, he ▸ hl⟩
  obtain ⟨_, hl⟩ := extract id tendsto_id
  refine ⟨ht, fun n f => ⟨(hl.2 n f).1, fun j => integrable_law ν hS _ _ n f,
    tendsto_of_subseq_tendsto ?_⟩⟩
  intro b hb
  obtain ⟨k, hk⟩ := extract b hb
  exact ⟨k, (hk.2 n f).2.2⟩

variable {ι : Type*} {w : ℕ → ℝ} {V : Set (FieldLaw 2)}

/-- The chart only controls paths on the chosen mesh. For each vanishing
sequence of spacings the comparison uses one sequence of mesh indices for
all observations, with convergence for each fixed observation. -/
theorem Short.probeLimit
    (hshort : Short w (fun n => law ν S (probeUnit ν S p) (a n) ∈ V))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hQ : Q ∈ clusterLaws ν S p) (hV : V ∈ 𝓝 Q)
    (observe : ι → Spacing → ℝ) (read : ι → FieldLaw 2 → ℝ)
    (sync : ∀ (d : ℕ → Spacing) (P : FieldLaw 2), Vanishing d →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (d j)) P →
      ∀ i, Tendsto (observe i ∘ d) atTop (𝓝 (read i P)))
    (sep : ∀ P ∈ clusterLaws ν S p, (∀ i, read i P = read i Q) → P = Q)
    (speed : ∀ i, ∃ K : ℝ, ∀ᶠ n in atTop,
      |observe i (a (n + 1)) - observe i (a n)| ≤ K * w n)
    (shift : ∀ d : ℕ → Spacing, Vanishing d →
      ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ i,
        Tendsto (fun j => observe i (d j) - observe i (a (b j))) atTop (𝓝 0)) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  let Y (n : ℕ) := law ν S (probeUnit ν S p) (a n)
  have compact (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) :
      ∃ (P : FieldLaw 2) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (Y ∘ b ∘ σ) atTop (𝓝 P) := by
    have hv : Vanishing (a ∘ b) := ha.comp hb
    obtain ⟨σ, P, hσ, hl, _⟩ := probe_extract hν hS hp hv
    exact ⟨P, σ, hσ, hl.1⟩
  have onMesh (b : ℕ → ℕ) (P : FieldLaw 2) (hb : Tendsto b atTop atTop)
      (hl : Tendsto (Y ∘ b) atTop (𝓝 P)) :
      ∀ i, Tendsto (observe i ∘ a ∘ b) atTop (𝓝 (read i P)) :=
    sync (a ∘ b) P (ha.comp hb) (probe_limit_of_tendsto hν hS hp (ha.comp hb) hl)
  have transfer (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p) :
      ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ i,
        Tendsto (observe i ∘ a ∘ b) atTop (𝓝 (read i P)) := by
    obtain ⟨d, hd, hl⟩ := hP
    obtain ⟨b, hb, hshift⟩ := shift d hd
    refine ⟨b, hb, fun i => ?_⟩
    have ht := sync d P hd (probe_limit_of_tendsto hν hS hp hd hl) i
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using ht.sub (hshift i)
  have hY : Tendsto Y atTop (𝓝 Q) := by
    obtain ⟨b, hb, ht⟩ := transfer Q hQ
    obtain ⟨P, σ, hσ, hP⟩ := compact b hb
    have hsub := hb.comp hσ.tendsto_atTop
    have he : P = Q := sep P ⟨a ∘ b ∘ σ, ha.comp hsub, hP⟩ fun i =>
      tendsto_nhds_unique (onMesh (b ∘ σ) P hsub hP i) ((ht i).comp hσ.tendsto_atTop)
    subst P
    exact hshort.tendsto (Y := Y) hV hsub hP compact (fun i => observe i ∘ a) read
      onMesh (fun c R hc hR => sep R ⟨a ∘ c, ha.comp hc, hR⟩) speed
  have heq (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p) : P = Q := by
    obtain ⟨b, hb, ht⟩ := transfer P hP
    exact sep P hP fun i => tendsto_nhds_unique (ht i) (onMesh b Q hb (hY.comp hb) i)
  have hs : (clusterLaws ν S p).Subsingleton :=
    fun P hP R hR => (heq P hP).trans (heq R hR).symm
  exact ⟨full_of_subsingleton hν hS hp hs hQ, hs.eq_singleton_of_mem hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
