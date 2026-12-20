module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Grid
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Continuous

/-! Weights on the unit interval. Concavity of the logarithm is imposed
only on the positive locus, whose boundary is Haar-null. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Set MeasureTheory Filter
open scoped Topology

def positivePart (w : ℝ → ℝ) : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ 0 < w x}

structure LineWeight (w : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x
  measurable : Measurable w
  bounded : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, w x ≤ C
  interior_pos : (interior (positivePart w)).Nonempty
  concave : ConcaveOn ℝ (positivePart w) (fun x => Real.log (w x))

variable {w : ℝ → ℝ}

theorem LineWeight.continuousOn (hw : LineWeight w) : ContinuousOn w (interior (positivePart w)) := by
  apply hw.concave.continuousOn_interior.rexp.congr
  exact fun _ hx => (Real.exp_log (interior_subset hx).2).symm

theorem LineWeight.ae_continuous (hw : LineWeight w) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ContinuousWithinAt w (Icc 0 1) x := by
  have hfront : ∀ᵐ x ∂volume, x ∉ frontier (positivePart w) := by
    rw [ae_iff]
    simpa using hw.concave.1.addHaar_frontier (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Ico,ae_restrict_of_ae hfront] with x hx hf
  by_cases h : x ∈ interior (positivePart w)
  · exact (hw.continuousOn.continuousAt (isOpen_interior.mem_nhds h)).continuousWithinAt
  have hn : x ∉ closure (positivePart w) := fun hc => hf ⟨hc,h⟩
  refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_
    (Ico_subset_Icc_self hx)
  have he := isClosed_closure.isOpen_compl.mem_nhds hn
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with y hy hy'
  exact le_antisymm (not_lt.mp (fun hy0 => hy' (subset_closure ⟨hy,hy0⟩))) (hw.nonneg y hy)

theorem grid_unit {N j : ℕ} (hj : j ≤ N) : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)⟩

def sampled (N : ℕ) (w : ℝ → ℝ) (j : ℕ) := w ((j : ℝ) / N)

theorem LineWeight.midpoint (hw : LineWeight w) {x y : ℝ} (hx : x ∈ positivePart w)
    (hy : y ∈ positivePart w) : w y * w x ≤ (w (x/2 + y/2))^2 := by
  have hg : (1/2 : ℝ) • x + (1/2 : ℝ) • y = x/2 + y/2 := by simp only [smul_eq_mul]; ring
  have ht := hw.concave.1 hx hy (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have h := hw.concave.2 hx hy (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  rw [hg] at ht h
  rw [← Real.log_le_log_iff (mul_pos hy.2 hx.2) (sq_pos_of_pos ht.2),
    Real.log_mul hy.2.ne' hx.2.ne',Real.log_pow]
  simp only [smul_eq_mul] at h
  push_cast
  linarith

theorem LineWeight.discrete (hw : LineWeight w) (N : ℕ) : Discrete N (sampled N w) := by
  have hn (i) (hi : i ≤ N) : 0 ≤ sampled N w i := hw.nonneg _ (grid_unit hi)
  refine ⟨hn,?_,?_⟩
  · intro j hj
    by_cases h : 0 < sampled N w (j+2) * sampled N w j
    · have hx : (j : ℝ) / N ∈ positivePart w :=
        ⟨grid_unit (by omega),pos_of_mul_pos_right h (hn _ hj)⟩
      have hy : ((j+2 : ℕ) : ℝ) / N ∈ positivePart w :=
        ⟨grid_unit hj,pos_of_mul_pos_left h (hn _ (by omega))⟩
      have he : ((j+1 : ℕ) : ℝ) / N = (j : ℝ) / N / 2 + ((j+2 : ℕ) : ℝ) / N / 2 := by
        push_cast
        ring
      unfold sampled
      rw [he]
      exact hw.midpoint hx hy
    · exact (not_lt.mp h).trans (sq_nonneg _)
  · intro i j k hij hjk hk hi hk'
    have hl : (i : ℝ) / N ∈ positivePart w := ⟨grid_unit (by omega),hi⟩
    have hr : (k : ℝ) / N ∈ positivePart w := ⟨grid_unit hk,hk'⟩
    have ht : (j : ℝ) / N ∈ Icc ((i : ℝ) / N) ((k : ℝ) / N) :=
      ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity),
       div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (by positivity)⟩
    exact (hw.concave.1.ordConnected.out hl hr ht).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
