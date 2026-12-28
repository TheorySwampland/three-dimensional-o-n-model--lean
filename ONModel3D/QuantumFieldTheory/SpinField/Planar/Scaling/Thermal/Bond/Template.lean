module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Window

/-! Comparing a shrinking inner magnetic template to the lattice bond.
Both estimates are made after the true exterior projection. Neither
the relative coefficient nor its sign needs to stabilize. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}

/-- Compare two separated annuli. The middle inequality uses only
continuum magnetic observations and an upper budget for the projected
inner second moment. The last bound is distance to the span of the
projected centered heat bond, in the original lattice Hilbert space. -/
def Comparison (ν : State) (hS : IsRawField S) (f : RealTest)
    (hup : ∀ i, 0 < u i) (L : Line Q) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ (b : ℝ) (W F : Test) (B : ℝ),
    0 < b ∧ 4*b < a ∧ b < ε*a ∧ Annular b W ∧ Annular a F ∧
    ‖L.sphere a - probe Q F‖ < ε ∧
    B - 2 * ⟪probe Q W, probe Q F⟫_ℝ + ‖probe Q F‖ ^ 2 < ε ^ 2 ∧
    (∀ᶠ i in atTop, ‖window ν hS f (u i) (hup i) a W‖ ^ 2 ≤ B) ∧
    ∀ᶠ i in atTop, ∃ c : ℝ, ‖window ν hS f (u i) (hup i) a W -
      c • P ν (width a (u i)) 0‖ < ε

variable {ν : State} {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {a : ℝ}

private theorem orient_near (hν : IsFreeBoundaryState betaChi ν)
    {n : ℕ} {ε c : ℝ} {x : Vector ν}
    (he : ‖c • P ν (width a n) 0 - x‖ < 2*ε)
    (hx : dist ‖x‖ 1 < 2*ε) :
    ∃ s : ℝ, |s| = 1 ∧ ‖s • near ν a n - x‖ < 6*ε := by
  let t := c * D ν (width a n)
  have hn : ‖near ν a n‖ = 1 := norm_direction hν _ _
  have ht : t • near ν a n = c • P ν (width a n) 0 := by
    rw [near, direction, smul_smul]
    unfold t
    rw [mul_assoc, mul_inv_cancel₀ (D_pos hν _).ne', mul_one]
  rw [← ht] at he
  have hd : dist |t| ‖x‖ < 2*ε := by
    have hh := (dist_norm_norm_le _ _).trans_lt he
    rwa [norm_smul, Real.norm_eq_abs, hn, mul_one] at hh
  have hs : ∃ s : ℝ, |s| = 1 ∧ |s-t| = abs (|t| - 1) := by
    rcases le_total 0 t with h | h
    · exact ⟨1,abs_one,by rw [abs_of_nonneg h, abs_sub_comm]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h, show -1 - t = -t - 1 by ring]⟩
  obtain ⟨s,hs,hs'⟩ := hs
  refine ⟨s,hs,?_⟩
  have hh : ‖s • near ν a n - t • near ν a n‖ < 4*ε := by
    rw [← sub_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, hs', ← Real.dist_eq]
    exact (dist_triangle _ ‖x‖ _).trans_lt ((add_lt_add hd hx).trans_eq (by ring))
  rw [← dist_eq_norm] at he hh ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hh he).trans_eq (by ring))

theorem Comparison.projective (h : Comparison ν hS f hup L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (ha : 0 < a) :
    Projective hS f hup (fun i => near ν a (u i)) (L.sphere a) := by
  intro ε hε
  have hd : 0 < ε / 6 := by positivity
  obtain ⟨b,W,F,B,_,_,_,_,hF,he,hb,hw,hr⟩ := h a ha _ hd
  refine ⟨F,he.trans (by linarith),?_⟩
  have ht := (strong_read hS f hup ν Q F).norm hc
  have hz : dist ‖probe Q F‖ 1 < ε / 6 := by
    rw [← L.unit ha, dist_comm]
    exact (dist_norm_norm_le _ _).trans_lt he
  filter_upwards [window_error hν hc hF hd hb hw, hr, Metric.tendsto_nhds.mp ht _ hd]
    with i hi hj hk
  obtain ⟨c,hc'⟩ := hj
  rw [norm_sub_rev, ← dist_eq_norm] at hc'
  rw [← dist_eq_norm] at hi
  rw [show ε = 6 * (ε / 6) by ring]
  refine orient_near hν (c := c) ?_ ?_
  · rw [← dist_eq_norm, two_mul]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hc' hi)
  · rw [two_mul]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hk hz)

theorem Comparison.realizes (h : Comparison ν hS f hup L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) : Realizes ν hS f hup L :=
  fun _ ha => (h.projective hν hc ha).orient (fun _ => norm_direction hν _ _) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
