module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Control

/-! Actual probe records and the characterization of visits to a cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

/-- The weighted, truncated readings in the original probe unit. -/
def data (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (s₀ ℓ : ℝ) (D : ℕ → Separate.Test) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hz : ∀ n j, |measurement ν S p (D j) (mesh s₀ ℓ n)| ≤ B j)
    (L : ℕ → ℝ) (n : ℕ) : V :=
  space.mask (L n) (record B (fun j => measurement ν S p (D j) (mesh s₀ ℓ n)) hB (hz n))

/-- The full weighted reading at the limit law. -/
def target (D : ℕ → Separate.Test) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (Q : FieldLaw 2)
    (hq : ∀ j, |Separate.read (D j) Q| ≤ B j) : V :=
  record B (fun j => Separate.read (D j) Q) hB hq

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {s₀ ℓ : ℝ} {D : ℕ → Separate.Test} {B : ℕ → ℝ} {Q : FieldLaw 2}
    {hB : ∀ j, 0 ≤ B j} {hz : ∀ n j, |measurement ν S p (D j) (mesh s₀ ℓ n)| ≤ B j}
    {hq : ∀ j, |Separate.read (D j) Q| ≤ B j} {L : ℕ → ℝ}

@[simp] theorem data_apply (n j : ℕ) :
    data ν S p s₀ ℓ D B hB hz L n j =
      if (j : ℝ) ≤ L n then Real.exp (-(j : ℝ)) / (1 + B j) *
        measurement ν S p (D j) (mesh s₀ ℓ n) else 0 := by
  simp only [data, mask_apply, record_apply]

@[simp] theorem target_apply (j : ℕ) :
    target D B hB Q hq j = Real.exp (-(j : ℝ)) / (1 + B j) * Separate.read (D j) Q := rfl

private theorem bounded_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (i : Separate.Test) :
    ∃ A ≥ (0 : ℝ), (∀ n, |measurement ν S p i (mesh s₀ ℓ n)| ≤ A) ∧
      ∀ P ∈ clusterLaws ν S p, |Separate.read i P| ≤ A := by
  classical
  obtain ⟨C, hC, htail⟩ := Observation.bounded_read hν hS hp i
  let X (n : ℕ) := measurement ν S p i (mesh s₀ ℓ n)
  have hx : ∀ᶠ n in atTop, |X n| ≤ C := (tendsto_time s₀ hℓ).eventually htail
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  let K := ∑ n ∈ Finset.range N, |X n|
  have hK : 0 ≤ K := Finset.sum_nonneg fun n _ => abs_nonneg _
  refine ⟨C + K, add_nonneg hC hK, fun n => ?_, fun P hP => ?_⟩
  · by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_add_of_nonneg_right hK)
    exact (Finset.single_le_sum (f := fun n => |X n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (le_add_of_nonneg_left hC)
  obtain ⟨a, ha, hP⟩ := hP
  have hb : ∀ᶠ j in atTop, |Separate.read i (law ν S (probeUnit ν S p) (a j))| ≤ C := by
    filter_upwards [(tendsto_neg_log ha).eventually htail] with j hj
    simpa only [spacing_neg_log] using hj
  exact (le_of_tendsto (Separate.sync (probe_limit_of_tendsto hν hS hp ha hP) i).abs hb).trans
    (le_add_of_nonneg_right hK)

/-- Along the actual visiting filter the masked records converge in the supremum norm. -/
theorem visit_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (hQ : Q ∈ clusterLaws ν S p) (hL : Tendsto L atTop atTop) :
    Tendsto (data ν S p s₀ ℓ D B hB hz L) (visit ν S p Q s₀ ℓ) (𝓝 (target D B hB Q hq)) :=
  tendsto_mask B hB hz hq
    (fun j => Separate.sync (probe_visit_limit hν hS hp (vanishing_mesh s₀ hℓ) hQ) (D j))
    (hL.mono_left inf_le_left)

/-- On a late mesh sequence the record limit determines the joint field limit. -/
theorem field_limit_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (hQ : Q ∈ clusterLaws ν S p)
    (hsep : ∀ P ∈ clusterLaws ν S p,
      (∀ j, Separate.read (D j) P = Separate.read (D j) Q) → P = Q)
    (hL : Tendsto L atTop atTop) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Tendsto (data ν S p s₀ ℓ D B hB hz L ∘ a) atTop (𝓝 (target D B hB Q hq)) ↔
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) Q := by
  let Z := data ν S p s₀ ℓ D B hB hz L
  let q := target D B hB Q hq
  have hm := vanishing_mesh s₀ hℓ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · apply probe_limit_of_tendsto hν hS hp (show Vanishing (mesh s₀ ℓ ∘ a) from hm.comp ha)
    refine tendsto_of_subseq_tendsto fun b hb => ?_
    have hab : Vanishing (mesh s₀ ℓ ∘ a ∘ b) := hm.comp (ha.comp hb)
    obtain ⟨k, P, hk, hP, _⟩ := probe_extract hν hS hp hab
    let c := a ∘ b ∘ k
    have hc : Tendsto c atTop atTop := ha.comp (hb.comp hk.tendsto_atTop)
    have hPm : P ∈ clusterLaws ν S p := ⟨mesh s₀ ℓ ∘ c, hm.comp hc, hP.1⟩
    have hsync (j : ℕ) : Tendsto (fun n => measurement ν S p (D j) (mesh s₀ ℓ (c n)))
        atTop (𝓝 (Separate.read (D j) P)) := Separate.sync hP (D j)
    have hPB (j : ℕ) : |Separate.read (D j) P| ≤ B j :=
      le_of_tendsto (hsync j).abs (.of_forall fun n => hz (c n) j)
    have hfit : Tendsto (Z ∘ c) atTop (𝓝 (target D B hB P hPB)) :=
      tendsto_mask B hB (fun n => hz (c n)) hPB hsync (hL.comp hc)
    have he : target D B hB P hPB = q :=
      tendsto_nhds_unique hfit (h.comp (hb.comp hk.tendsto_atTop))
    have hEQ : P = Q := hsep P hPm fun j => by
      have hcoord := congrArg (fun v : V => v j) he
      simp only [q, target_apply] at hcoord
      exact mul_left_cancel₀ (div_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg zero_lt_one (hB j))).ne'
        hcoord
    exact ⟨k, hEQ ▸ hP.1⟩
  exact (visit_limit (D := D) (hB := hB) (hz := hz) (hq := hq) hν hS hp hℓ hQ hL).comp
    ((tendsto_probe_visit_iff hν hS hp hm).mpr ⟨ha, h⟩)

/-- One countable probe record works for every cluster law of the original lattice family. -/
theorem probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (s₀ : ℝ) :
    ∃ (D : ℕ → Separate.Test) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
      (hz : ∀ n j, |measurement ν S p (D j) (mesh s₀ ℓ n)| ≤ B j),
      ∀ Q ∈ clusterLaws ν S p, ∃ hq : ∀ j, |Separate.read (D j) Q| ≤ B j,
        ∀ L : ℕ → ℝ, Tendsto L atTop atTop →
          let Z := data ν S p s₀ ℓ D B hB hz L
          let z := target D B hB Q hq
          Tendsto Z (visit ν S p Q s₀ ℓ) (𝓝 z) ∧
            ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (Z ∘ a) atTop (𝓝 z) →
              Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 Q) := by
  obtain ⟨D, hD⟩ := separate_all hν hS hp
  choose B hB hz hcluster using fun j => bounded_mesh (s₀ := s₀) hν hS hp hℓ (D j)
  refine ⟨D, B, hB, fun n j => hz j n, fun Q hQ => ⟨fun j => hcluster j Q hQ, fun L hL => ⟨?_, ?_⟩⟩⟩
  · exact visit_limit hν hS hp hℓ hQ hL
  intro a ha h
  exact ((field_limit_iff hν hS hp hℓ hQ (fun P hP => hD P hP Q hQ) hL ha).mp h).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record
end
