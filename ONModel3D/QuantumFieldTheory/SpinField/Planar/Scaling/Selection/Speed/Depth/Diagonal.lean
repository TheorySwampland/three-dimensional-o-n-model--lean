module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Window
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.CountablyGenerated

/-! One depth inside the prescribed bound works for every eventual
rule of a countably generated visit filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter
open Meet (PositiveScale window)

theorem Reserve.diagonal {l : Filter ℕ} [l.IsCountablyGenerated] {w μ : ℕ → ℝ}
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    (hm : ∀ᶠ n in l, 0 ≤ μ n) (ho : window w =o[l] μ) :
    ∃ D : ℕ → ℝ, (∀ᶠ n in l, 0 ≤ D n ∧ D n ≤ μ n) ∧ window w =o[l] D ∧
      ∀ P : ℕ → Prop, (∀ᶠ n in l, P n) → ∀ᶠ n in l, D n ≤ (reach P n : ℝ) := by
  classical
  obtain ⟨B, hB⟩ := l.exists_antitone_basis
  let cap (k n : ℕ) : ℝ := min (reach (fun i => i ∈ B k) n : ℝ) (μ n)
  have hfixed (k : ℕ) : ∀ᶠ n in l, (k : ℝ) * window w n ≤ cap k n := by
    filter_upwards [hr.contains hw (hB.mem k) (k : ℝ),
      (ho.const_mul_left (k : ℝ)).bound one_pos, hm] with n hn hμ hμ₀
    rw [Real.norm_of_nonneg hμ₀, one_mul] at hμ
    exact le_min hn.le ((le_abs_self _).trans hμ)
  let levels (n : ℕ) : Finset ℕ := insert 0
    ((Finset.range (n + 1)).filter fun k : ℕ => (k : ℝ) * window w n ≤ cap k n)
  let idx (n : ℕ) : ℕ := (levels n).max' (Finset.insert_nonempty ..)
  have hidx_mem (n : ℕ) : idx n ∈ levels n := Finset.max'_mem _ _
  have hidx_le (k : ℕ) : ∀ᶠ n in l, k ≤ idx n := by
    filter_upwards [hfixed k, (eventually_ge_atTop k).filter_mono hl] with n hn hk
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hn⟩))
  let D (n : ℕ) := cap (idx n) n
  have hD : ∀ᶠ n in l, 0 ≤ D n ∧ D n ≤ μ n :=
    hm.mono fun _ hn => ⟨le_min (Nat.cast_nonneg _) hn, min_le_right _ _⟩
  have hlarge : ∀ᶠ n in l, (idx n : ℝ) * window w n ≤ D n := by
    filter_upwards [hidx_le 1] with n hn
    have hne : idx n ≠ 0 := Nat.ne_of_gt hn
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp (hidx_mem n)).resolve_left hne)).2
  refine ⟨D, hD, ?_, ?_⟩
  · apply IsLittleO.of_bound
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
    filter_upwards [hidx_le k, hlarge, hw.large, hD] with n hnk hn hw' hd
    have hscale : 1 ≤ c * (idx n : ℝ) := by
      have h := (div_le_iff₀ hc).mp (hk.le.trans (Nat.cast_le.mpr hnk))
      simpa only [mul_comm] using h
    have hwin := zero_le_one.trans hw'
    rw [Real.norm_of_nonneg hwin, Real.norm_of_nonneg hd.1]
    calc
      window w n ≤ c * (idx n : ℝ) * window w n :=
        (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hscale hwin)
      _ = c * ((idx n : ℝ) * window w n) := mul_assoc _ _ _
      _ ≤ c * D n := mul_le_mul_of_nonneg_left hn hc.le
  · intro P hP
    obtain ⟨k, hk⟩ := hB.mem_iff.mp hP
    filter_upwards [hidx_le k] with n hn
    obtain ⟨i, hi, hb⟩ := reach_witness P n
    have hb' : i = 0 ∨ ¬ i ∈ B (idx n) :=
      hb.imp id fun h hmem => h (hk (hB.antitone hn hmem))
    have hreach := reach_le_dist (fun i => i ∈ B (idx n)) n i hb'
    exact (min_le_left _ _).trans (Nat.cast_le.mpr (hreach.trans_eq hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
