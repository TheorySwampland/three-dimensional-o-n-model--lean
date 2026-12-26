module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateArm
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Linear
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Shell

/-! Select a single translating window by averaging the share of one
ordinary end. The arm estimate then moves all k ends together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open MeasureTheory StatisticalMechanics.PhaseDiagram.Decay
open StatisticalMechanics.PhaseDiagram.Threshold (BoundaryState)
open Duration (Window windowed windowed_nonneg slot slot_apply)
open Graph.State (arm share mass arm_le)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {ι : Type} [Fintype ι]

private theorem select {c f : ι → ℝ} {B : ℝ} (hc : ∀ u, 0 ≤ c u) (hs : ∑ u, c u = 1)
    (h : ∑ u, c u * f u ≤ B) : ∃ u, 0 < c u ∧ f u ≤ B := by
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hp : 0 < c a := lt_of_le_of_ne (hc a) hne.symm
  by_contra! hbad
  refine h.not_gt ?_
  calc
    B = ∑ u, c u * B := by rw [← Finset.sum_mul, hs, one_mul]
    _ < _ := by
      refine Finset.sum_lt_sum (fun u _ => ?_) ⟨a, ha, mul_lt_mul_of_pos_left (hbad a hp) hp⟩
      rcases (hc u).eq_or_lt with hu | hu
      · rw [← hu, zero_mul, zero_mul]
      exact (mul_lt_mul_of_pos_left (hbad u hu) hu).le

private theorem replicate_nonneg {p : Window} (hp : 0 ≤ p) (k : ℕ) :
    ∀ v ∈ Multiset.replicate k p, 0 ≤ v := fun _ hv => Multiset.eq_of_mem_replicate hv ▸ hp

/-- The k-arm inequality controls the repeated table from a single slot.
A slot with positive weight also deals with the case of zero denominator. -/
theorem arm_cover (h : BoundaryState β ν) (hij : i ≠ j) {p W : Window}
    (hp : 0 ≤ p) (hW : 0 ≤ W) {q : ι → Window} (hq : ∀ u, 0 ≤ q u)
    {c : ι → ℝ} (hc : ∀ u, 0 ≤ c u) (hs : ∑ u, c u = 1)
    (hcover : ∑ u, c u • q u ≤ W) (k : ℕ) :
    ∃ u, windowed i j ν (.replicate k p) (.replicate k (q u)) ≤
      windowed i j ν (.replicate k p) (.replicate k W) := by
  cases k with
  | zero =>
    obtain ⟨u, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact ⟨u, by simp⟩
  | succ k =>
    let P := Multiset.replicate (k+1) p
    let M := Multiset.replicate k W
    let L := slot i j ν P M
    have hP := replicate_nonneg hp (k+1)
    have hM := replicate_nonneg hW k
    have hav : ∑ u, c u * L (q u) ≤ L W := by
      have hb : L (∑ u, c u • q u) ≤ L W := Leg.negative_mono h hij hP hM hcover
      simpa only [map_sum, map_smul, smul_eq_mul] using hb
    obtain ⟨u, hcu, hu⟩ := select (f := fun u => L (q u)) hc hs hav
    refine ⟨u, ?_⟩
    have hw (x : Window) : windowed i j ν P (.replicate (k+1) x) =
        windowed i j ν P (x ::ₘ .replicate k x) := by rw [Multiset.replicate_succ]
    have he : windowed i j ν P (.replicate (k+1) W) = L W := hw W
    have hq' : 0 ≤ L (q u) := by
      refine windowed_nonneg h hij hP fun v hv => ?_
      rcases Multiset.mem_cons.mp hv with rfl | hv
      · exact hq u
      exact hM _ hv
    rcases (hq'.trans hu).eq_or_lt with hz | hpos
    · have hle : c u • q u ≤ W :=
        (Finset.single_le_sum (f := fun a => c a • q a)
          (fun a _ => smul_nonneg (hc a) (hq a)) (Finset.mem_univ u)).trans hcover
      have hm := Combine.windowed_mono h hij hP (hq u) hW hcu.le hle (k+1)
      rw [he, ← hz] at hm
      rw [he, ← hz]
      exact nonpos_of_mul_nonpos_right hm (pow_pos hcu _)
    · have hshare : share i j ν p (k+1) W (q u) = L (q u) / L W := by
        rw [share, Nat.add_sub_cancel, he]
        rfl
      have hA : 0 < arm i j ν p (k+1) W := by
        rw [arm, mass, Multiset.card_replicate, he]
        exact div_pos hpos (by positivity)
      have ht := arm_le h hij hp hW (hq u) (by omega) hA
      rw [hshare] at ht
      have hle := (div_le_one hA).mp
        (ht.trans (pow_le_one₀ (div_nonneg hq' hpos.le) ((div_le_one hpos).mpr hu)))
      simp only [arm, mass, Multiset.card_replicate] at hle
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < ((k+1).factorial : ℝ))).mp hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
