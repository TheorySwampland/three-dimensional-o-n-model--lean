module

public import UniqueCFT.Entropy.Partition.Law
public import UniqueCFT.Entropy.Strip.Rate
public import UniqueCFT.Entropy.SweepExterior
import Mathlib.Tactic.Linarith

/-! Limit of unmeasured entropies in exhausting finite boxes. Purity
is used in the finite boxes only. In particular a complement of a
fixed window need not have a limiting entropy of its own. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Filter Finset
open scoped Topology

/-- The record is the first finite set in R. Only the empty record
needs a limit as the volume grows. -/
structure Box (S : Finset Site → ℝ) (U : ℕ → Finset Site)
    (R : ℕ → Finset Site → Finset Site → ℝ) : Prop where
  grow : Tendsto U atTop atTop
  finite : ∀ᶠ n in atTop, Law (U n) (R n)
  read : ∀ A : Finset Site, Tendsto (fun n => R n ∅ A) atTop (𝓝 (S A))

namespace Box

variable {S : Finset Site → ℝ} {U : ℕ → Finset Site}
  {R : ℕ → Finset Site → Finset Site → ℝ}

private theorem complement {T : Finset Site → Finset Site → ℝ} {F P : Finset Site}
    (h : Law F T) (hp : P ⊆ F) : T ∅ (F \ P) = T ∅ P := by
  have he : PureOn (T ∅) F := by simpa using h.pure _ (empty_subset F)
  exact he _ _ disjoint_sdiff_self_left (sdiff_union_of_subset hp)

theorem outside_eq {T : Finset Site → Finset Site → ℝ} {F P K : Finset Site}
    (h : Law F T) (hp : P ⊆ K) (hk : K ⊆ F) :
    info T ∅ P (F \ K) = T ∅ P + T ∅ K - T ∅ (K \ P) := by
  have he : P ∪ (F \ K) = F \ (K \ P) := by
    rw [sdiff_sdiff_eq_sdiff_union (hp.trans hk), union_comm]
  rw [info, cmi, union_empty, empty_union, h.empty _ (empty_subset F), sub_zero,
    he, complement h hk, complement h (sdiff_subset.trans hk)]

theorem empty (h : Box S U R) : S ∅ = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (h.read ∅) tendsto_const_nhds
    (h.finite.mono fun n hn => hn.empty _ (empty_subset (U n)))

theorem submod (h : Box S U R) : Submodular S := by
  intro A B
  exact le_of_tendsto_of_tendsto ((h.read _).add (h.read _)) ((h.read _).add (h.read _))
    (h.finite.mono fun n hn => hn.submodular _ (empty_subset (U n)) A B)

theorem tendsto_info (h : Box S U R) (A B : Finset Site) :
    Tendsto (fun n => info (R n) ∅ A B) atTop (𝓝 (cmi S A ∅ B)) :=
  (((h.read _).add (h.read _)).sub (h.read _)).sub (h.read _)

theorem exterior (h : Box S U R) : ExteriorMonotone S := by
  intro A B P K ha hp hd
  have eq : cmi S A ∅ B = S A + S B - S (A ∪ B) := by
    simp [cmi, h.empty]
  rw [← eq]
  apply le_of_tendsto_of_tendsto (h.tendsto_info A B)
    (((h.read P).add (h.read K)).sub (h.read (K \ P)))
  filter_upwards [h.finite, h.grow.eventually_ge_atTop K, h.grow.eventually_ge_atTop B]
    with n hn hk hb
  rw [← outside_eq hn hp hk]
  exact (hn.submodular _ (empty_subset _)).cmi_mono ha (subset_sdiff.mpr ⟨hb, hd⟩)
    (disjoint_sdiff_self_right.mono_left hp)

theorem triangle (h : Box S U R) (A B : Finset Site) (hab : A ⊆ B) :
    S (B \ A) ≤ S A + S B := by
  have hu := h.exterior ∅ ∅ A B (empty_subset _) hab (disjoint_empty_left _)
  rw [union_empty, h.empty] at hu
  linarith only [hu]

theorem positive (h : Box S U R) (A : Finset Site) : 0 ≤ S A := by
  have hu := h.triangle A A (Subset.refl _)
  rw [show A \ A = ∅ by simp, h.empty] at hu
  linarith only [hu]

/-- Submodularity bounds an increment from above. Purity gives the
reverse bound through the triangle inequality. Translation invariance
then supplies one common constant, the entropy of the origin. -/
theorem site (h : Box S U R) (ht : TranslationInvariant S) : SiteBound S (S {0}) := by
  intro i A
  have hi : S {i} = S {0} := by simpa using ht i {0}
  rw [← hi]
  by_cases hm : i ∈ A
  · rw [insert_eq_of_mem hm, sub_self, abs_zero]
    exact h.positive _
  have hs := h.submod {i} A
  rw [show ({i} : Finset Site) ∩ A = ∅ by simp [hm], singleton_union, h.empty] at hs
  have hu := h.triangle {i} (insert i A) (singleton_subset_iff.mpr (mem_insert_self _ _))
  rw [show insert i A \ {i} = A by ext x; by_cases he : x = i <;> simp [he, hm]] at hu
  exact abs_le.mpr ⟨by linarith only [hu], by linarith only [hs]⟩

theorem entropy (h : Box S U R) (ht : TranslationInvariant S) : StripEntropy S (S {0}) :=
  ⟨h.submod, ht, h.positive, h.site ht, h.empty, h.triangle⟩

end Box

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
