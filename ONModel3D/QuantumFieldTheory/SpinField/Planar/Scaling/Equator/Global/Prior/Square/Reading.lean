module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured
public import UniqueCFT.Entropy.Partition.Measurement
import Mathlib.Tactic.Linarith

/-! # Two separate readings of the angles

Read a collar of the first region, and then a second collar further
out. The information between two regions is at most the classical
information between the collars and the averaged entropies left after
each reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory Filter UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open scoped Topology
open Plane (data block layer sample record stage)

variable {n : ℕ} {Z E D A P Q C W : Finset Sweep.Site}

/-- Forgetting the second reading changes the gain of the first one by
at most the classical information of the two readings. -/
theorem record_exchange (hz : Z ⊆ layer n) (he : E ⊆ layer n \ Z) (hd : D ⊆ layer n \ (Z ∪ E))
    (ha : A ⊆ layer n \ (Z ∪ E ∪ D)) :
    record n Z A - record n (Z ∪ E) A ≤ cmi (sample n) (flat Z) (flat E) (flat D) +
      (record n (Z ∪ D) A - record n (Z ∪ D ∪ E) A) := by
  obtain ⟨he₁, he₂⟩ := Finset.subset_sdiff.mp he
  obtain ⟨hd₁, hd₂⟩ := Finset.subset_sdiff.mp hd
  have hu : Z ∪ E ∪ D ⊆ layer n := Finset.union_subset (Finset.union_subset hz he₁) hd₁
  have hl := information_limit (ν := sample n) he₂.symm hd₂.symm
    fun S hs => sample_fine (flat_box (hs.trans hu))
  refine le_of_tendsto_of_tendsto
    ((Plane.tendsto_stage n Z A).sub (Plane.tendsto_stage n (Z ∪ E) A))
    (hl.add ((Plane.tendsto_stage n (Z ∪ D) A).sub (Plane.tendsto_stage n (Z ∪ D ∪ E) A)))
    (.of_forall fun k => ?_)
  have h₁ := Plane.block_mono (le_refl k) he
  have h₂ := Plane.block_mono (le_refl k) hd
  have h₃ := Plane.block_mono (le_refl k) ha
  simp only [Plane.block_sdiff, Plane.block_union] at h₁ h₂ h₃
  have h := exchange (data (sample n)) h₁ h₂ h₃
  simpa only [stage, Plane.block_union] using h

section Law

variable {U : Finset Sweep.Site} {S : Finset Sweep.Site → Finset Sweep.Site → ℝ} (h : Law U S)

include h

theorem law_triangle (hz : Z ⊆ U) (hp : P ⊆ U \ Z) (hq : Q ⊆ U \ Z) (hd : Disjoint P Q) :
    S Z Q ≤ S Z P + S Z (P ∪ Q) := by
  let R := (U \ Z) \ (P ∪ Q)
  have h₁ := h.pure Z hz Q (P ∪ R) (by unfold R; grind [Finset.disjoint_left])
    (by ext i; unfold R; grind)
  have h₂ := h.pure Z hz (P ∪ Q) R (by unfold R; grind [Finset.disjoint_left])
    (by ext i; unfold R; grind)
  have h₃ := h.submodular Z hz P R
  rw [show P ∩ R = ∅ by ext i; unfold R; grind, h.empty Z hz] at h₃
  linarith only [h₁, h₂, h₃]

theorem law_nonneg (hz : Z ⊆ U) (hp : P ⊆ U \ Z) : 0 ≤ S Z P := by
  have h₁ := law_triangle h hz hp (Finset.empty_subset _) (Finset.disjoint_empty_right P)
  rw [Finset.union_empty, h.empty Z hz] at h₁
  linarith only [h₁]

theorem info_le_twice (hz : Z ⊆ U) (hp : P ⊆ U \ Z) (hq : Q ⊆ U \ Z) (hd : Disjoint P Q) :
    info S Z P Q ≤ 2 * S Z P := by
  rw [h.info_eq hz]
  linarith only [law_triangle h hz hp hq hd]

theorem law_readings {c : ℝ} (hz : Z ⊆ U) (hw : W ⊆ U \ Z) (hd : D ⊆ U \ Z) (hq : Q ⊆ U \ Z)
    (hp : P ⊆ W) (hc : C ⊆ W) (hpc : Disjoint P C) (hwd : Disjoint W D) (hwq : Disjoint W Q)
    (hdq : Disjoint D Q)
    (hx : S Z Q - S (Z ∪ C) Q ≤ c + (S (Z ∪ D) Q - S (Z ∪ D ∪ C) Q)) :
    info S Z P Q ≤ c + 2 * S (Z ∪ C) P + S (Z ∪ D) W := by
  have hC : C ⊆ U \ Z := hc.trans hw
  have hP : P ⊆ U \ (Z ∪ C) := by grind [Finset.disjoint_left]
  have hQ : Q ⊆ U \ (Z ∪ C) := by grind [Finset.disjoint_left]
  have hzc : Z ∪ C ⊆ U := Finset.union_subset hz (hC.trans Finset.sdiff_subset)
  have hzd : Z ∪ D ⊆ U := Finset.union_subset hz (hd.trans Finset.sdiff_subset)
  have h₁ := info_le_twice h hzc hP hQ (hwq.mono_left hp)
  have h₂ := h.gain_mono hz hC Finset.subset_union_left
    (Finset.union_subset hP hQ)
  let R := (U \ (Z ∪ D)) \ W
  have hW : W ⊆ U \ (Z ∪ D) := by grind [Finset.disjoint_left]
  have hR : R ⊆ U \ (Z ∪ D ∪ C) := by unfold R; grind
  have hQR : Q ⊆ R := by unfold R; grind [Finset.disjoint_left]
  have h₃ := h.gain_mono hzd (hc.trans hW) hQR hR
  have h₄ := h.pure _ hzd W R disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hW)
  have h₅ := law_nonneg h (Finset.union_subset hzd (hC.trans Finset.sdiff_subset)) hR
  rw [h.info_eq hz]
  rw [h.info_eq hzc] at h₁
  linarith only [h₁, h₂, h₃, h₄, h₅, hx]

end Law

/-- Two readings between separated regions, for the averaged entropies
of the free cube. -/
theorem two_readings (hz : Z ⊆ layer n) (hw : W ⊆ layer n \ Z) (hd : D ⊆ layer n \ Z)
    (hq : Q ⊆ layer n \ Z) (hp : P ⊆ W) (hc : C ⊆ W) (hpc : Disjoint P C) (hwd : Disjoint W D)
    (hwq : Disjoint W Q) (hdq : Disjoint D Q) :
    info (record n) Z P Q ≤ cmi (sample n) (flat Z) (flat C) (flat D) +
      2 * record n (Z ∪ C) P + record n (Z ∪ D) W :=
  law_readings (Plane.record_law n) hz hw hd hq hp hc hpc hwd hwq hdq
    (record_exchange hz (hc.trans hw) (by grind [Finset.disjoint_left])
      (by grind [Finset.disjoint_left]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
