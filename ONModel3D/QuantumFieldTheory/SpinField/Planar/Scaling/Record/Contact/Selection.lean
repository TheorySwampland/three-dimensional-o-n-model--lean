module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Separation

/-! A near supremum selects the coarse radius once for all finer
ones. First the free volume is sent to infinity at a fixed outer
scale, then a single subsequence of the outer scales is retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian
open IntegerCharge.Growth.History (State)

@[expose] noncomputable def score (ν : State) (V : Annulus) (j k N : ℕ) : ℝ :=
  cost ν j (count (N := N) V.C V.a V.A j (2^(j-k)))

@[expose] noncomputable def mass (ν : State) (V : Annulus) (j N : ℕ) : ℝ :=
  cost ν j (crossing V j (N := N))

@[expose] noncomputable def apartMass (ν : State) (V : Annulus) (j k l N : ℕ) : ℝ :=
  cost ν j (isolated V j (2^(j-k)) (2^(j-l)) (N := N))

variable {ν : State} {V : Annulus} {u : ℕ → ℕ} {d D : ℝ} {m : ℕ}

/-- Uniform boundedness of the packing counts is only needed at
each fixed refinement, with the same upper bound for all refinements. -/
theorem select (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d)
    (hu : Tendsto u atTop atTop)
    (hc : ∀ᶠ n in atTop, ∃ᶠ N in atTop, d ≤ mass ν V (u n) N)
    (hb : ∀ l ≥ m, ∀ᶠ n in atTop, ∀ᶠ N in atTop, score ν V (u n) l N ≤ D) :
    ∃ k ≥ m, ∃ w : ℕ → ℕ, StrictMono w ∧
      ∀ l ≥ k+2, ∀ᶠ n in atTop, ∃ᶠ N in atTop, d/2 ≤ apartMass ν V (u (w n)) k l N := by
  let S := {b : ℝ | ∃ k ≥ m, ∃ᶠ n in atTop, ∃ᶠ N in atTop,
    d ≤ mass ν V (u n) N ∧ b ≤ score ν V (u n) k N}
  have hn : S.Nonempty :=
    ⟨0,m,le_rfl,hc.frequently.mono fun _ h => h.mono fun _ h' =>
      ⟨h',cost_nonneg hν ..⟩⟩
  have hbd : BddAbove S := by
    refine ⟨D,?_⟩
    rintro b ⟨l,hl,h⟩
    obtain ⟨n,hn,ht⟩ := (h.and_eventually (hb l hl)).exists
    obtain ⟨N,hN,hN'⟩ := (hn.and_eventually ht).exists
    exact hN.2.trans hN'
  obtain ⟨b,⟨k,hk,hs⟩,hnear⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup S) (half_pos hd))
  obtain ⟨w,hw,hh⟩ := extraction_of_frequently_atTop hs
  refine ⟨k,hk,w,hw,fun l hl => ?_⟩
  have ht : ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ¬ (d ≤ mass ν V (u n) N ∧ b + d/2 ≤ score ν V (u n) l N) := by
    have hx : ¬ ∃ᶠ n in atTop, ∃ᶠ N in atTop,
        d ≤ mass ν V (u n) N ∧ b + d/2 ≤ score ν V (u n) l N := by
      intro ha
      have hm : b+d/2 ∈ S := ⟨l,by omega,ha⟩
      linarith only [hnear,le_csSup hbd hm]
    exact (not_frequently.mp hx).mono fun _ h => not_frequently.mp h
  filter_upwards [hw.tendsto_atTop.eventually ht,(hu.comp hw.tendsto_atTop).eventually
    (eventually_ge_atTop l)] with n hN hj
  change l ≤ u (w n) at hj
  refine ((hh n).and_eventually hN).mono fun N h => ?_
  have h₁ : score ν V (u (w n)) l N < b + d/2 :=
    lt_of_not_ge fun he => h.2 ⟨h.1.1,he⟩
  have hr : 4 * 2^(u (w n)-l) ≤ (2:ℕ)^(u (w n)-k) := by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : mass ν V (u (w n)) N + score ν V (u (w n)) k N ≤
      apartMass ν V (u (w n)) k l N + score ν V (u (w n)) l N :=
    isolation_cost ν V N _ hr
  linarith only [he,h₁,h.1.1,h.1.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
