module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

/-! One sublinear average over logarithmic lengths implies recurrence.
The locations of the low readings need not stabilize with the base
radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial

open Filter
open scoped Topology

/-- The sum of the heat readings at radii 2^i (n+1), without moving
away from the integer lattice. -/
def cost (t : Trial) (L n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, (t.band (multiple (2 ^ i - 1) n)).heat

theorem sparse_of_cost {t : Trial} (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
    ∀ᶠ n in atTop, t.cost L n < L * ε) : t.Sparse := by
  intro ε hε
  obtain ⟨L, hL⟩ := h ε hε
  refine ⟨(Finset.range L).image (fun i => 2 ^ i - 1), ?_⟩
  filter_upwards [hL] with n hn
  by_contra! hbad
  apply hn.not_ge
  have hsum := Finset.sum_le_sum (s := Finset.range L)
    (fun i hi => hbad (2 ^ i - 1) (Finset.mem_image_of_mem _ hi))
  simpa only [cost, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum

theorem sparse_of_bound {t : Trial} {B : ℕ → ℝ}
    (h : ∀ L : ℕ, ∀ᶠ n in atTop, t.cost L n ≤ B L)
    (hb : Tendsto (fun L => B L / L) atTop (𝓝 0)) :
    t.Sparse := by
  apply sparse_of_cost
  intro ε hε
  obtain ⟨L, hL, hpos⟩ := ((hb.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
  refine ⟨L, ?_⟩
  filter_upwards [h L] with n hn
  exact hn.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ (Nat.cast_pos.mpr hpos)).mp hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial
end
