module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Ginibre

/-! On a large enough multiple of the window scale, any ordinary
line going from a new dipole to an older center is small. This uses
the sliding estimate for the first harmonic only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]

def Far (r : ℕ) (x y : Site) : Prop := (r:ℝ) ≤ dist x y

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ} {x y : Site}

theorem Far.symm (h : Far r x y) : Far r y x := by
  unfold Far at *
  rwa [dist_comm]

theorem Far.mono (h : Far r x y) (hs : s ≤ r) : Far s x y :=
  (Nat.cast_le.mpr hs).trans h

theorem Far.shift {L : ℕ} (h : Far ((L+1)*s) x y) {z : Site} (hz : z ∈ box s) :
    Far (L*s) (x+z) y := by
  have hd : dist x (x+z) ≤ s := by
    rw [dist_comm, dist_self_add_left]
    exact Critical.mem_box_norm.mp hz
  unfold Far at *
  push_cast at h ⊢
  linarith only [dist_triangle x (x+z) y, hd, h]

theorem far_magnetic (hν : IsFreeBoundaryState β ν) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ s : ℕ, 0 < s → ∀ x y, Far (L*s) x y →
      twoPoint ν (x-y) ≤ ε * magnetic ν s := by
  obtain ⟨A,hA,ha⟩ := magnetic_scale hν
  obtain ⟨B,hB,hb⟩ := magnetic_far hν 1
  obtain ⟨L,hl⟩ := exists_nat_gt (B*A/ε)
  have hp : 0 < (L:ℝ) := lt_trans (by positivity) hl
  have hL : 0 < L := by exact_mod_cast hp
  refine ⟨L,hL,fun s hs x y h => ?_⟩
  have hu := hb (L*s) (Nat.mul_pos hL hs) x y (by rw [Nat.cast_one,one_mul]; exact h)
  have hv := ha s (L*s) hs (Nat.le_mul_of_pos_left s hL)
  refine (hu.trans (mul_le_mul_of_nonneg_left hv hB.le)).trans ?_
  rw [← mul_assoc, ← mul_assoc, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (magnetic_pos hν s).le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hi := (div_lt_iff₀ he).mp hl
  exact (mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg s)).trans_eq (by ring)

theorem far_pair (hν : IsFreeBoundaryState β ν) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ s : ℕ, 0 < s → ∀ x y, Far (L*s) x y →
      reading ν s 1 [.fixed x] [.fixed y] ≤ ε * magnetic ν s ∧
      reading ν s 1 [.window x] [.fixed y] ≤ ε * magnetic ν s := by
  obtain ⟨L,hL,h⟩ := far_magnetic hν he
  refine ⟨L+1,by omega,fun s hs x y hxy => ?_⟩
  simp only [reading_pair hν, avg_fixed, avg_window]
  refine ⟨h s hs x y (hxy.mono (Nat.mul_le_mul_right _ (Nat.le_succ _))),?_⟩
  apply (div_le_iff₀ (volume_pos s)).mpr
  exact (Finset.sum_le_card_nsmul _ _ _ (fun _ hz => h s hs _ y (hxy.shift hz))).trans_eq
    (by rw [nsmul_eq_mul, mul_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
