module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Arm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Comparison.Arm

/-! Selection inside a finite cover of a magnetic window. The
chosen window has a positive coefficient, so the zero-mass case
can be treated by monotonicity before forming any quotient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open StatisticalMechanics.PhaseDiagram.Decay
open Duration (Window windowed slot slot_apply)
open Graph.State (arm share mass)
open Collision.Split (select replicate_nonneg)

variable {ν : Collision.State} {ι : Type} [Fintype ι]

private theorem monotone (hν : Active ν) {P : Multiset Window}
    (hP : ∀ v ∈ P, 0 ≤ v) {u w : Window} (hu : 0 ≤ u) (hw : 0 ≤ w) {r : ℝ}
    (hr : 0 ≤ r) (hl : r • u ≤ w) (k : ℕ) :
    r ^ k * windowed 0 1 ν P (.replicate k u) ≤ windowed 0 1 ν P (.replicate k w) := by
  have h₁ := Duration.replace_le hν.window_positive hP hw (.replicate k (r • u)) (fun v hv => by
    rw [Multiset.eq_of_mem_replicate hv]
    exact ⟨smul_nonneg hr hu,hl⟩) 0 (by simp)
  have h₂ := Duration.windowed_smul (i := 0) (j := 1) (ν := ν) P 0 r (.replicate k u)
  simp only [Multiset.map_replicate,Multiset.card_replicate,add_zero] at h₁ h₂
  rwa [h₂] at h₁

theorem arm_cover (hν : Active ν) {p W : Window}
    (hp : 0 ≤ p) (hW : 0 ≤ W) {q : ι → Window} (hq : ∀ u, 0 ≤ q u)
    {c : ι → ℝ} (hc : ∀ u, 0 ≤ c u) (hs : ∑ u, c u = 1)
    (hcover : ∑ u, c u • q u ≤ W) (k : ℕ) :
    ∃ u, windowed 0 1 ν (.replicate k p) (.replicate k (q u)) ≤
      windowed 0 1 ν (.replicate k p) (.replicate k W) := by
  cases k with
  | zero =>
    obtain ⟨u, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact ⟨u, by simp⟩
  | succ k =>
    let P := Multiset.replicate (k+1) p
    let M := Multiset.replicate k W
    let L := slot 0 1 ν P M
    have hP := replicate_nonneg hp (k+1)
    have hM := replicate_nonneg hW k
    have hav : ∑ u, c u * L (q u) ≤ L W := by
      have hb : L (∑ u, c u • q u) ≤ L W := Duration.slot_mono hν.window_positive hP hM hcover
      simpa only [map_sum, map_smul, smul_eq_mul] using hb
    obtain ⟨u, hcu, hu⟩ := select (f := fun u => L (q u)) hc hs hav
    refine ⟨u, ?_⟩
    have hw (x : Window) : windowed 0 1 ν P (.replicate (k+1) x) =
        windowed 0 1 ν P (x ::ₘ .replicate k x) := by rw [Multiset.replicate_succ]
    have he : windowed 0 1 ν P (.replicate (k+1) W) = L W := hw W
    have hq' : 0 ≤ L (q u) := by
      refine hν.window_positive _ _ hP fun v hv => ?_
      rcases Multiset.mem_cons.mp hv with rfl | hv
      · exact hq u
      exact hM _ hv
    rcases (hq'.trans hu).eq_or_lt with hz | hpos
    · have hle : c u • q u ≤ W :=
        (Finset.single_le_sum (f := fun a => c a • q a)
          (fun a _ => smul_nonneg (hc a) (hq a)) (Finset.mem_univ u)).trans hcover
      have hm := monotone hν hP (hq u) hW hcu.le hle (k+1)
      rw [he, ← hz] at hm
      rw [he, ← hz]
      exact nonpos_of_mul_nonpos_right hm (pow_pos hcu _)
    · have hshare : share 0 1 ν p (k+1) W (q u) = L (q u) / L W := by
        rw [share, Nat.add_sub_cancel, he]
        rfl
      have hA : 0 < arm 0 1 ν p (k+1) W := by
        rw [arm, mass, Multiset.card_replicate, he]
        exact div_pos hpos (by positivity)
      have ht := hν.arm_le hp hW (hq u) (by omega) hA
      rw [hshare] at ht
      have hle := (div_le_one hA).mp
        (ht.trans (pow_le_one₀ (div_nonneg hq' hpos.le) ((div_le_one hpos).mpr hu)))
      simp only [arm, mass, Multiset.card_replicate] at hle
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < ((k+1).factorial : ℝ))).mp hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
