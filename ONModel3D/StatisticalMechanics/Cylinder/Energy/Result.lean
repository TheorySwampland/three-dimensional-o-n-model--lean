module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Cluster
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Euler
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Translation

/-! Passage from a uniform estimate on translated traces to the
model heat trace in an individual momentum block or in the whole space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Filter Real

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {p : Option Momentum} {β ρ lead c ε : ℝ}

theorem extract_estimate (hR : IsType R) (hp : Admissible L p) (hr : 0 < r) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : tail N (π * L.val) < ε / 2)
    {f : Square L → ℂ} (hf : ∀ y, ‖f y - (u : ℂ) * translated R r y‖ < ε / 2) :
    |(extract p f).re - u * heat R p r| < ε := by
  have he := extract_dist p (g := fun y => (u : ℂ) * translated R r y) hf
  rw [extract_mul, extract_translated hR L p hr, ← Complex.ofReal_mul] at he
  have ha : |(extract p f).re - u * periodic L R p r| < ε/2 :=
    (Complex.abs_re_le_norm _).trans_lt he
  have hb : |u * periodic L R p r - u * heat R p r| < ε/2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hu]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hu').trans (alias_le hR hp hr)).trans_lt ht
  refine (abs_sub_le _ (u * periodic L R p r) _).trans_lt ?_
  simpa only [add_halves] using add_lt_add ha hb

theorem trace (hR : IsType R) (hp : Admissible L p) (hr : 0 < r) (hc : 0 ≤ shift ρ c L)
    (ht : tail N (π * L.val) < ε / 2) {f : Square L → ℂ}
    (hf : ∀ y, ‖f y - (Real.exp (-(r : ℝ) * shift ρ c L) : ℂ) * translated R r y‖ < ε / 2)
    (hfin : ∀ E : ℝ, Module.Finite ℂ (copies β lead L R p {E}))
    (he : HasSum (fun E : ℝ => (((Module.finrank ℂ (copies β lead L R p {E}) : ℝ) *
        Real.exp (-(r : ℝ) * L.val * E) : ℝ) : ℂ)) (extract p f)) :
    TraceEstimate β ρ lead c L R p r ε := by
  have hu := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) hc)
  exact ⟨hfin, (extract p f).re, heat R p r, ((Complex.hasSum_iff _ _).mp he).1,
    heat_sum hR p hr, extract_estimate hR hp hr (Real.exp_pos _).le hu ht hf⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
