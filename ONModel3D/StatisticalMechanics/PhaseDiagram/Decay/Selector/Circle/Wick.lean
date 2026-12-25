module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Leg
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Match

/-! The pairing formula, nullcone/diagram.md (2). A mean of labels with arbitrary complex
colour vectors is the sum over the perfect matchings of the labels of the products of half
the bilinear products along the edges, with nonnegative weights which only depend on the
sites. The weight of a matching is the mass of the bridges along its edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open Graph.Bridge
open LayerBridge.Capacity (exchange continuous_exchange)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ} {s : Finset ι}

/-- The bridges along the edges of a matching `σ` of `s`, at the squared radii `q`. -/
def bond (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (x : ι → I) (s : Finset ι)
    (σ : Equiv.Perm ι) (q : I → ℝ) : ℝ :=
  if h : s.Nonempty then
    ∫ T, left q (fun r => bond u v hJ i j x ((s.erase (s.min' h)).erase (σ (s.min' h)))
      (Equiv.swap (s.min' h) (σ (s.min' h)) * σ) r) T
        ∂link u v hJ (x (s.min' h)) (x (σ (s.min' h)))
  else (vacancy (graph u v J hJ) i j q).toReal
termination_by s.card
decreasing_by
  exact Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem (s.min'_mem h))

omit [Fintype ι] in
theorem bond_empty (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (σ : Equiv.Perm ι) (q : I → ℝ) :
    bond u v hJ i j x ∅ σ q = (vacancy (graph u v J hJ) i j q).toReal := by
  rw [bond, dite_eq_right Finset.not_nonempty_empty]

omit [Fintype ι] in
theorem bond_step (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (hs : s.Nonempty) (σ : Equiv.Perm ι)
    (q : I → ℝ) : bond u v hJ i j x s σ q =
      ∫ T, left q (bond u v hJ i j x ((s.erase (s.min' hs)).erase (σ (s.min' hs)))
        (Equiv.swap (s.min' hs) (σ (s.min' hs)) * σ)) T
          ∂link u v hJ (x (s.min' hs)) (x (σ (s.min' hs))) := by
  rw [bond, dite_eq_left hs]

omit [Fintype ι] in
theorem measurable_bond (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (s : Finset ι) (σ : Equiv.Perm ι) :
    Measurable (bond u v hJ i j x s σ) := by
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [funext (bond_empty (i := i) (j := j) hJ x σ)]
      exact (measurable_vacancy _ i j).ennreal_toReal
    · rw [funext (bond_step (i := i) (j := j) hJ x hs σ)]
      have hb := ih ((s.erase (s.min' hs)).erase (σ (s.min' hs)))
        ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset (s.min'_mem hs)))
        (Equiv.swap (s.min' hs) (σ (s.min' hs)) * σ)
      have hm : Measurable fun p : (I → ℝ) × (I → ℝ) => left p.1 (bond u v hJ i j x
          ((s.erase (s.min' hs)).erase (σ (s.min' hs)))
            (Equiv.swap (s.min' hs) (σ (s.min' hs)) * σ)) p.2 := by
        have hS : MeasurableSet {p : (I → ℝ) × (I → ℝ) | p.2 ∈ below p.1} := by
          have he : {p : (I → ℝ) × (I → ℝ) | p.2 ∈ below p.1} =
              ⋂ y : I, {p : (I → ℝ) × (I → ℝ) | p.2 y < p.1 y} := by
            ext p
            simp [below]
          rw [he]
          refine MeasurableSet.iInter fun y => measurableSet_lt ?_ ?_
          · exact (measurable_pi_apply y).comp measurable_snd
          · exact (measurable_pi_apply y).comp measurable_fst
        exact (hb.comp (measurable_fst.sub measurable_snd)).indicator hS
      exact (hm.stronglyMeasurable.integral_prod_right (ν := link u v hJ (x (s.min' hs))
        (x (σ (s.min' hs))))).measurable

omit [DecidableEq I] in
theorem full_one (hJ : ∀ e, 0 ≤ J e) (q : I → ℝ) : full u v hJ i j (1 : Field I N) q =
    ((vacancy (graph u v J hJ) i j q).toReal : ℂ) := by
  have h := Graph.Source.average_labels (N := N) (u := u) (v := v) (J := dim u v J q)
    (i := i) (j := j)
  have h1 : mom u v J (1 : Field I N) q = 1 := by
    have hz : (LeeYang.partition (exchange (N := N) u v (dim u v J q)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos
        (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)).ne'
    simp only [mom, map_one, Graph.Source.average, one_mul]
    rw [integral_complex_ofReal]
    exact div_self hz
  rw [full, h1, mul_one]

/-- The weight along an edge. -/
def half (w : ι → Fin N → ℂ) (k l : ι) : ℂ := 1 / 2 * (w k ⬝ᵥ w l)

/-- The pairing formula together with the bounds of the weights. -/
theorem wick_bound (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (s : Finset ι) (hq : ∀ x, 0 < q x)
    (hQ : q ≤ 1) :
    (∀ σ ∈ matchings s, 0 ≤ bond u v hJ i j x s σ q ∧ bond u v hJ i j x s σ q ≤
      2 ^ Fintype.card ι * ‖full u v hJ i j (legs (fun _ => Pi.single i 1) x s) q‖) ∧
    ∀ w : ι → Fin N → ℂ, full u v hJ i j (legs w x s) q =
      ∑ σ ∈ matchings s, edgeProd (half w) σ * bond u v hJ i j x s σ q := by
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    -- the formula implies the upper bound, by the choice of one real colour for all labels
    have hupper (hn : ∀ σ ∈ matchings s, 0 ≤ bond u v hJ i j x s σ q)
        (hf : ∀ w : ι → Fin N → ℂ, full u v hJ i j (legs w x s) q =
          ∑ σ ∈ matchings s, edgeProd (half w) σ * bond u v hJ i j x s σ q) :
        ∀ σ ∈ matchings s, bond u v hJ i j x s σ q ≤
          2 ^ Fintype.card ι * ‖full u v hJ i j (legs (fun _ => Pi.single i 1) x s) q‖ := by
      intro σ hσ
      have he (τ : Equiv.Perm ι) : edgeProd (half fun _ : ι => (Pi.single i 1 : Fin N → ℂ)) τ =
          (((1 / 2 : ℝ) ^ (Finset.univ.filter fun k => k < τ k).card : ℝ) : ℂ) := by
        rw [edgeProd, Finset.prod_congr rfl fun k _ => show half (fun _ : ι =>
          (Pi.single i 1 : Fin N → ℂ)) k (τ k) = 1 / 2 by simp [half], Finset.prod_const]
        push_cast
        rfl
      rw [hf]
      simp only [he, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real]
      have h0 (τ) (hτ : τ ∈ matchings s) : 0 ≤ (1 / 2 : ℝ) ^
          (Finset.univ.filter fun k => k < τ k).card * bond u v hJ i j x s τ q :=
        mul_nonneg (by positivity) (hn τ hτ)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg h0)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum h0 hσ) (by positivity))
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (hn σ hσ) ?_
      have hc : (Finset.univ.filter fun k => k < σ k).card ≤ Fintype.card ι := Finset.card_le_univ _
      calc (1 : ℝ) = 2 ^ Fintype.card ι * (1 / 2) ^ Fintype.card ι := by
            rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc) (by positivity)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hn : ∀ σ ∈ matchings (∅ : Finset ι), 0 ≤ bond u v hJ i j x ∅ σ q := fun σ _ => by
        rw [bond_empty]; exact ENNReal.toReal_nonneg
      have hf (w : ι → Fin N → ℂ) : full u v hJ i j (legs w x ∅) q =
          ∑ σ ∈ matchings (∅ : Finset ι), edgeProd (half w) σ * bond u v hJ i j x ∅ σ q := by
        rw [matchings_empty, Finset.sum_singleton, bond_empty, show legs w x ∅ = 1 from rfl,
          full_one]
        simp [edgeProd]
      exact ⟨fun σ hσ => ⟨hn σ hσ, hupper hn hf σ hσ⟩, hf⟩
    set m := s.min' hs with hmdef
    have hm : m ∈ s := s.min'_mem hs
    have hsub (k : ι) : (s.erase m).erase k ⊂ s :=
      (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hm)
    have hfix {k : ι} {τ : Equiv.Perm ι} (hτ : τ ∈ matchings ((s.erase m).erase k)) :
        τ m = m ∧ τ k = k := by
      have h2 := (mem_matchings.mp hτ).2
      exact ⟨by simpa using (h2 m).not.mpr (by simp), by simpa using (h2 k).not.mpr (by simp)⟩
    have hstep {k : ι} {τ : Equiv.Perm ι} (hτ : τ ∈ matchings ((s.erase m).erase k)) :
        bond u v hJ i j x s (Equiv.swap m k * τ) q = ∫ T, left q (bond u v hJ i j x
          ((s.erase m).erase k) τ) T ∂link u v hJ (x m) (x k) := by
      have hσ : (Equiv.swap m k * τ) m = k := by simp [(hfix hτ).1]
      rw [bond_step hJ x hs, ← hmdef, hσ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hi {k : ι} {τ : Equiv.Perm ι} (hτ : τ ∈ matchings ((s.erase m).erase k)) :
        Integrable (left q (bond u v hJ i j x ((s.erase m).erase k) τ)) (link u v hJ (x m) (x k)) := by
      refine (((integrable_left h hJ hq hQ (x m) (x k) (legs (fun _ => Pi.single i 1) x
        ((s.erase m).erase k))).norm).const_mul (2 ^ Fintype.card ι)).mono'
          (measurable_left (measurable_bond hJ x _ τ) q).aestronglyMeasurable ?_
      filter_upwards [raw_nonneg (graph u v J hJ) (Pi.single (x m) 1) (Pi.single (x k) 1)] with T hT
      by_cases hb : T ∈ below q
      · have hr := (ih _ (hsub k) (left_pos hb) ((sub_le_self _ hT).trans hQ)).1 τ hτ
        simp only [left, indicator_of_mem hb]
        rw [Real.norm_of_nonneg hr.1]
        exact hr.2
      · simp only [left, indicator_of_notMem hb, norm_zero, mul_zero, le_refl]
    have hf (w : ι → Fin N → ℂ) : full u v hJ i j (legs w x s) q =
        ∑ σ ∈ matchings s, edgeProd (half w) σ * bond u v hJ i j x s σ q := by
      rw [show legs w x s = leg (w m) (x m) * legs w x (s.erase m) from
        (Finset.mul_prod_erase s _ hm).symm, pull_leg h hJ hq hQ, sum_matchings hm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : m < k := lt_of_le_of_ne (s.min'_le k (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk).symm
      have h1 : ∀ᵐ T ∂link u v hJ (x m) (x k),
          left q (full u v hJ i j (legs w x ((s.erase m).erase k))) T =
            ∑ τ ∈ matchings ((s.erase m).erase k), edgeProd (half w) τ *
              ((left q (bond u v hJ i j x ((s.erase m).erase k) τ) T : ℝ) : ℂ) := by
        filter_upwards [raw_nonneg (graph u v J hJ) (Pi.single (x m) 1) (Pi.single (x k) 1)]
          with T hT
        by_cases hb : T ∈ below q
        · simp only [left, indicator_of_mem hb]
          exact (ih _ (hsub k) (left_pos hb) ((sub_le_self _ hT).trans hQ)).2 w
        · simp only [left, indicator_of_notMem hb, Complex.ofReal_zero, mul_zero,
            Finset.sum_const_zero]
      rw [integral_congr_ae h1, integral_finsetSum _ fun τ hτ => (hi hτ).ofReal.const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [integral_const_mul, integral_complex_ofReal, hstep hτ,
        edgeProd_swap _ hlt (hfix hτ).1 (hfix hτ).2, half]
      ring
    have hn : ∀ σ ∈ matchings s, 0 ≤ bond u v hJ i j x s σ q := by
      intro σ hσ
      have h1 := mem_swap (m := m) hσ
      have h2 := hstep h1
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h2
      rw [h2]
      refine integral_nonneg_of_ae ?_
      filter_upwards [raw_nonneg (graph u v J hJ) (Pi.single (x m) 1) (Pi.single (x (σ m)) 1)]
        with T hT
      by_cases hb : T ∈ below q
      · simp only [left, indicator_of_mem hb]
        exact ((ih _ (hsub (σ m)) (left_pos hb) ((sub_le_self _ hT).trans hQ)).1 _ h1).1
      · simp only [left, indicator_of_notMem hb, Pi.zero_apply, le_refl]
    exact ⟨fun σ hσ => ⟨hn σ hσ, hupper hn hf σ hσ⟩, hf⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
