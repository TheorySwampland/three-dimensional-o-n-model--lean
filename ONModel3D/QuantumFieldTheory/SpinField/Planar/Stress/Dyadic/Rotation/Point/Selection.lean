module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Markov

/-!
# Simultaneous avoidance on a short grid

Each forbidden quadratic test excludes at most two grid points.
Counting directly avoids a measurability assumption on the good set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

variable {I : Type*} [Fintype I] {d : ℕ} {δ : ℝ}

/-- Three mutually separated positions cannot all be bad. -/
def Sparse (δ : ℝ) (E : ℝ → Prop) : Prop :=
  ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
    δ ≤ |a-b| → δ ≤ |a-c| → δ ≤ |b-c| → ¬ E a → ¬ E b → ¬ E c → False

theorem select (E : I → ℝ → Prop) (hs : ∀ i, Sparse δ (E i))
    (u : ℕ → ℝ) (k : ℕ) (hk : Fintype.card I * 2 ≤ k)
    (hu : ∀ i ≤ k, u i ∈ Icc (0 : ℝ) 1)
    (hd : ∀ i j : ℕ, i ≠ j → δ ≤ |u i - u j|) :
    ∃ i ≤ k, ∀ a, E a (u i) := by
  classical
  let bad (a : I) := (Finset.range (k+1)).filter fun i => ¬ E a (u i)
  have hcard (a : I) : (bad a).card ≤ 2 := by
    by_contra! hf
    obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp hf
    have hbad (v) (hv : v ∈ bad a) : u v ∈ Icc (0 : ℝ) 1 ∧ ¬ E a (u v) :=
      ⟨hu _ (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)),
        (Finset.mem_filter.mp hv).2⟩
    exact hs a _ (hbad _ hi).1 _ (hbad _ hj).1 _ (hbad _ hl).1
      (hd _ _ hij) (hd _ _ hil) (hd _ _ hjl) (hbad _ hi).2 (hbad _ hj).2 (hbad _ hl).2
  have hlt : (Finset.univ.biUnion bad).card < (Finset.range (k+1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt
      (Finset.card_biUnion_le_card_mul Finset.univ bad 2 (fun i _ => hcard i))
      (Nat.lt_succ_of_le (by simpa only [Finset.card_univ] using hk))
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), fun a => by
    by_contra ha
    exact hi' (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, ha⟩⟩)⟩

private theorem apart (x h : ℝ) {i j : ℕ} (hij : i ≠ j) :
    |h| ≤ |(x + (i : ℝ) * h) - (x + j * h)| := by
  have he : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with hi | hj
    · rw [abs_sub_comm]
      exact (show (1 : ℝ) ≤ j - (i : ℝ) from by
        rw [le_sub_iff_add_le, add_comm]
        exact_mod_cast hi).trans (le_abs_self _)
    · exact (show (1 : ℝ) ≤ i - (j : ℝ) from by
        rw [le_sub_iff_add_le, add_comm]
        exact_mod_cast hj).trans (le_abs_self _)
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) he

theorem cover_of_sparse (E : I → ℝ → Prop) (hδ : 0 < δ)
    (hs : ∀ i, Sparse δ (E i))
    (hw : (Fintype.card I : ℝ) * 2 * δ ≤ 1/2)
    (hm : 8 * (d : ℝ)^2 * ((Fintype.card I : ℝ) * 2 * δ) ≤ 1) :
    Cover (fun x => ∀ i, E i x) d := by
  intro x hx
  let k := Fintype.card I * 2
  have hx' : (k : ℝ) * δ ≤ 1/2 := by simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using hw
  obtain ⟨h, hh, hh'⟩ : ∃ h : ℝ, |h| = δ ∧ ∀ i ≤ k,
      x + (i : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
    have hle (i : ℕ) (hi : i ≤ k) : (i : ℝ) * δ ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hδ.le).trans hx'
    rcases le_total x (1/2) with hx₀ | hx₀
    · refine ⟨δ, abs_of_pos hδ, fun i hi => ⟨add_nonneg hx.1 (by positivity), ?_⟩⟩
      linarith only [hx₀, hle i hi]
    · refine ⟨-δ, by rw [abs_neg, abs_of_pos hδ], fun i hi => ?_⟩
      rw [mul_neg]
      exact ⟨by linarith only [hx₀, hle i hi],
        (add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))).trans hx.2⟩
  obtain ⟨i, hi, he⟩ := select E hs (fun j => x + j * h) k le_rfl hh'
    (fun _ _ hn => hh.ge.trans (apart x h hn))
  refine ⟨_, hh' i hi, he, ?_⟩
  rw [add_sub_cancel_left, abs_mul, hh, abs_of_nonneg (Nat.cast_nonneg i)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hδ.le) (by positivity)) ?_
  simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using hm

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
