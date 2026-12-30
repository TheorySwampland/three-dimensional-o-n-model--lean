module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At each temperature, releasing a record costs at most the
classical information of the two readings. A dyadic cover controls
that information on a single side of a rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square

open MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open Equator.Plane (data block layer stage)
open Equator.Prior (flat)
open Equator.Prior.Square
open scoped Topology

section

variable (β : ℝ)
variable {n : ℕ} {Z E D A P Q C W : Finset Sweep.Site}

/-- Forgetting the second reading changes the gain of the first one by
at most the classical information of the two readings. -/
theorem record_exchange (hz : Z ⊆ layer n) (he : E ⊆ layer n \ Z) (hd : D ⊆ layer n \ (Z ∪ E))
    (ha : A ⊆ layer n \ (Z ∪ E ∪ D)) :
    record β n Z A - record β n (Z ∪ E) A ≤ Equator.Prior.cmi (sample β n) (flat Z) (flat E) (flat D) +
      (record β n (Z ∪ D) A - record β n (Z ∪ D ∪ E) A) := by
  obtain ⟨he₁, he₂⟩ := Finset.subset_sdiff.mp he
  obtain ⟨hd₁, hd₂⟩ := Finset.subset_sdiff.mp hd
  have hu : Z ∪ E ∪ D ⊆ layer n := Finset.union_subset (Finset.union_subset hz he₁) hd₁
  have hl := information_limit (ν := sample β n) he₂.symm hd₂.symm
    fun S hs => fits_fine (Volume.cube_fits β (flat_box (hs.trans hu)))
  refine le_of_tendsto_of_tendsto
    ((tendsto_stage β n Z A).sub (tendsto_stage β n (Z ∪ E) A))
    (hl.add ((tendsto_stage β n (Z ∪ D) A).sub (tendsto_stage β n (Z ∪ D ∪ E) A)))
    (.of_forall fun k => ?_)
  have h₁ := Equator.Plane.block_mono (le_refl k) he
  have h₂ := Equator.Plane.block_mono (le_refl k) hd
  have h₃ := Equator.Plane.block_mono (le_refl k) ha
  simp only [Equator.Plane.block_sdiff, Equator.Plane.block_union] at h₁ h₂ h₃
  have h := exchange (data (sample β n)) h₁ h₂ h₃
  simpa only [stage, Equator.Plane.block_union] using h

/-- Two readings between separated regions, for the averaged entropies
of the free cube. -/
theorem two_readings (hz : Z ⊆ layer n) (hw : W ⊆ layer n \ Z) (hd : D ⊆ layer n \ Z)
    (hq : Q ⊆ layer n \ Z) (hp : P ⊆ W) (hc : C ⊆ W) (hpc : Disjoint P C) (hwd : Disjoint W D)
    (hwq : Disjoint W Q) (hdq : Disjoint D Q) :
    info (record β n) Z P Q ≤ Equator.Prior.cmi (sample β n) (flat Z) (flat C) (flat D) +
      2 * record β n (Z ∪ C) P + record β n (Z ∪ D) W :=
  law_readings (record_law β n) hz hw hd hq hp hc hpc hwd hwq hdq
    (record_exchange β hz (hc.trans hw) (by grind [Finset.disjoint_left])
      (by grind [Finset.disjoint_left]))

end

open UniqueCFT.Entropy.Sweep

variable {β : ℝ}
variable (F : Frame) {n : ℕ} {C d : ℝ} {J P Q : Finset QFTModel.ONModel3D.Site}

theorem cost (hd : 192 < d) (hC : 0 ≤ C) (hB : Blocked β n C) (hn : F.extent (18 * (F.size + d)) ≤ n)
    (hJ : J ⊆ box n) (hP : P ⊆ box n) (hQ : Q ⊆ box n) (hc : Equator.Prior.Sheet.Covered 2 1 (J ∪ P))
    (hPJ : Disjoint P J) (hQJ : Disjoint Q J) (hPQ : Disjoint P Q)
    (r : QFTModel.ONModel3D.Site → ℝ)
    (low : ∀ p ∈ P, d ≤ r p) (high : ∀ p ∈ P, r p ≤ 2 * (F.size + d))
    (near : ∀ p ∈ P, |F.v p| ≤ r p) (up : ∀ p ∈ P, |(p 0 : ℝ)| ≤ r p)
    (far : ∀ p ∈ P, ∀ q ∈ Q, r p ≤ 16 * ‖p - q‖)
    (flat : ∀ p ∈ P, ∀ q ∈ P, |(p 0 : ℝ) - q 0| ≤
      ‖position F.ω (below p) - position F.ω (below q)‖ + 2) :
    Equator.Prior.cmi (sample β n) J P Q ≤ 5 * 1028 ^ 2 * C * (1 + F.size / d) := by
  have hd0 : 0 < d := by linarith
  have hr := F.size_nonneg
  have ha : 0 ≤ F.size / d := by positivity
  let N := ⌊2 * (1 + F.size / d)⌋₊ + 1
  have hN : (N : ℝ) ≤ 2 * (1 + F.size / d) + 1 := by
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  let c (p : QFTModel.ONModel3D.Site) : Σ _ : ℕ, ℤ × ℤ :=
    ⟨scale d (r p), cell (2 ^ scale d (r p) * d / 128) (position F.ω (below p))⟩
  have hm : ∀ p ∈ P, c p ∈ F.grid d N := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := scale_spec hd0 (low p hp)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),
      mem_cells (by positivity) ((near p hp).trans h₂.le)⟩
    have h₃ : (scale d (r p) : ℝ) < 2 ^ scale d (r p) := by exact_mod_cast Nat.lt_two_pow_self
    have h₄ : (2:ℝ) ^ scale d (r p) ≤ 2 * (1 + F.size / d) := by
      have h := (le_div_iff₀ hd0).mpr (h₁.trans (high p hp))
      refine h.trans_eq ?_
      field_simp
      ring
    exact h₃.le.trans h₄
  rw [cmi_eq]
  refine (blocks (Equator.Prior.entropy (sample β n)) J P Q (F.grid d N) c hC hPJ hm ?_).trans ?_
  · rintro ⟨j, k⟩ _ I hJI hIJ hdis ⟨o, ho⟩
    obtain ⟨hoP, hco⟩ := Finset.mem_filter.mp ho
    have hj : scale d (r o) = j := congrArg Sigma.fst hco
    obtain ⟨h₁, h₂⟩ := scale_spec hd0 (low o hoP)
    rw [hj] at h₁ h₂
    let e := 2 ^ j * d
    have he : 192 < e := by
      have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      unfold e
      nlinarith only [hd, this]
    let s := ⌈e / 64⌉₊ + 2
    have hs₁ : e / 64 + 2 ≤ s := by
      unfold s
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact add_le_add (Nat.le_ceil _) le_rfl
    have hs₂ : (s : ℝ) < e / 64 + 3 := by
      unfold s
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.ceil_lt_add_one (show 0 ≤ e / 64 by linarith)]
    have h₃ : (s : ℝ) ≤ r o := by linarith
    rw [← cmi_eq]
    refine hB s o (by unfold s; omega) ?_ I _ Q
      (hIJ.trans (Finset.union_subset hJ hP)) (hc.mono hIJ) ?_ hQ ?_ hdis ?_
    · intro q hq
      rw [mem_ball, Nat.cast_mul, Nat.cast_ofNat] at hq
      rw [mem_box]
      have h₄ := F.norm_le_extent (near o hoP) (up o hoP)
      have h₅ : ‖q‖ ≤ ‖q - o‖ + ‖o‖ := by simpa using norm_add_le (q - o) o
      have h₆ := high o hoP
      refine le_trans ?_ hn
      unfold Equator.Prior.Square.Frame.extent at h₄ ⊢
      linarith
    · intro p hp
      obtain ⟨hpP, hcp⟩ := Finset.mem_filter.mp hp
      have hjp : scale d (r p) = j := congrArg Sigma.fst hcp
      have hcell : cell (e / 128) (position F.ω (below p)) = cell (e / 128) (position F.ω (below o)) := by
        have h := hcp.trans hco.symm
        simp only [c, hj, hjp] at h
        exact eq_of_heq (Sigma.mk.inj h).2
      have hz := near_of_cell (by linarith) hcell
      rw [mem_ball]
      exact norm_le_of (Nat.cast_nonneg _) F.ω (by linarith [flat p hpP o hoP]) (by linarith)
    · refine Finset.disjoint_left.mpr fun q hq hb => ?_
      rw [mem_ball, Nat.cast_mul, Nat.cast_ofNat] at hb
      have h := far o hoP q hq
      rw [norm_sub_rev] at h
      linarith
    · exact Finset.disjoint_of_subset_right hIJ (Finset.disjoint_union_right.mpr ⟨hQJ, hPQ.symm⟩)
  · have h := mul_le_mul_of_nonneg_right (F.grid_card hd0 hN) hC
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square
end
