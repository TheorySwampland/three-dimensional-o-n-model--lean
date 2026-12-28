module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith

/-! The first packing uses submodularity on the finite output
matrices. For the exterior comparison, only the conditional entropy
of a finite collection of outputs is used. No entropy of an entire
exterior appears. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line

open UniqueCFT.Entropy Filter Finset

variable {Q : ℝ → ℝ → ℝ → Prop} {G : ℝ → ℝ} {a : Rail.Ledger G} {C ρ : ℝ}

/-- Output labels are grouped by side. -/
def outputs (s : Bool) (n : ℕ) := (range n).image fun i => (s, i)

private theorem mem_outputs {s t : Bool} {i n : ℕ} :
    (s, i) ∈ outputs t n ↔ t = s ∧ i < n := by
  simp [outputs, and_comm]

private theorem outputs_succ (s : Bool) (i : ℕ) :
    outputs s (i + 1) = outputs s i ∪ {(s, i)} := by
  simp [outputs, range_add_one]

/-- The second side can be retained in its entirety on every prefix
of the first side. -/
theorem increment {S : Finset (Bool × ℕ) → ℝ} (h : Submodular S)
    {i n : ℕ} (hi : i < n) :
    cmi S (outputs true i) ∅ (outputs false n) + cmi S {(true, i)} ∅ {(false, i)} ≤
      cmi S (outputs true (i + 1)) ∅ (outputs false n) +
      cmi S {(true, i)} ∅ (outputs true i) := by
  have hm : cmi S {(true, i)} ∅ {(false, i)} ≤
      cmi S {(true, i)} ∅ (outputs true i ∪ outputs false n) := by
    apply h.cmi_mono (Subset.refl _)
    · exact singleton_subset_iff.mpr (mem_union_right _ (mem_outputs.mpr ⟨rfl, hi⟩))
    · simp [mem_outputs]
  rw [cmi_chain, empty_union] at hm
  rw [outputs_succ, cmi_symm S (outputs true i ∪ _), cmi_chain, empty_union,
    cmi_symm S (outputs false n) ∅, cmi_symm S (outputs false n) (outputs true i)]
  linarith only [hm]

theorem Copies.of_submodular
    (h : ∀ D : ℝ, 1 ≤ D → ∀ v : ℝ, Q D (D ^ 2) v → ∀ (W : ℝ) (n : ℕ), 0 < n →
      n * (D ^ 2 + 20 * D) ≤ W →
      ∃ S : Finset (Bool × ℕ) → ℝ, Submodular S ∧
        Q D W (cmi S (outputs true n) ∅ (outputs false n)) ∧
        ∀ i < n, v ≤ cmi S {(true, i)} ∅ {(false, i)} ∧
          cmi S {(true, i)} ∅ (outputs true i) ≤ C * D ^ (1 + ρ)) :
    Copies Q C ρ := by
  intro D hD v hv W n hn hW
  obtain ⟨S, hs, hq, hpair⟩ := h D hD v hv W n hn hW
  refine ⟨fun i => cmi S (outputs true i) ∅ (outputs false n),
    fun i => cmi S {(true, i)} ∅ (outputs true i), ?_, hq, fun i hi =>
      ⟨(add_le_add le_rfl (hpair i hi).1).trans (increment hs hi), (hpair i hi).2⟩⟩
  simp [cmi, outputs]

/-- S is ordinary entropy of the probes. P and R are their conditional
entropies relative to the initial and retreated exterior. The enlarged
probe information uses only the latter conditional entropy. -/
theorem Detector.of_conditional
    (h : ∀ D : ℝ, 1 ≤ D → ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∀ᶠ d : ℝ in atTop,
      ∀ v : ℝ, Q D (K * d) v → ∀ L : ℝ, ∀ u : Rail.Pair L, u ≤ Rail.flat u.val.length →
      ∀ n : ℕ, 0 < n → ∀ x : ℕ → ℝ, Placement u D (K * d) d n x →
      ∃ S P R : Finset ℕ → ℝ, S ∅ = 0 ∧ P ∅ = 0 ∧ R ∅ = 0 ∧ Submodular P ∧
        R (range n) - P (range n) ≤ a.cost u (Rail.flat u.val.length) ∧
        ∀ i < n, v ≤ S {i} - P {i} ∧
          S {i} + R (range i) - R (range (i + 1)) ≤ C * d ^ ρ) :
    Detector Q a ρ := by
  intro D hD K hK
  obtain ⟨B, hb⟩ := h D hD K hK
  refine ⟨B, ?_⟩
  filter_upwards [hb] with d hd v hv L u hu n hn x hplace
  obtain ⟨S, P, R, hs, hp, hr, hm, hcost, hpr⟩ := hd v hv L u hu n hn x hplace
  let next (f : Finset ℕ → ℝ) (i : ℕ) := S {i} + f (range i) - f (range (i + 1))
  refine ⟨fun i => S (range i) - P (range i), fun i => S (range i) - R (range i),
    next P, next R, next S, by simp [hs, hp], by simp [hs, hr],
    by linarith only [hcost], ?_⟩
  intro i hi
  have hm' := hm {i} (range i)
  rw [show ({i} : Finset ℕ) ∩ range i = ∅ by simp, singleton_union, ← range_add_one, hp] at hm'
  unfold next
  refine ⟨by linarith, by linarith, ?_, (hpr i hi).2⟩
  linarith only [hm', (hpr i hi).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
