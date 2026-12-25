module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Result

/-! The bounds of the coefficient. If it were small along a sequence, the three-point
function would vanish at almost all pairs of points and, being bounded, also in the
mean over the shell, against twoplane/regular.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Growth (triple)
open Tensor (point corner shell measurable_corner norm_corner_le norm_point_le sum_eq_integral)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The normalized three-point function in the shell as a function of two points. -/
def density (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) (R : ℕ)
    (q : Space × Space) : ℝ :=
  if corner R q.1 ∈ S ∧ corner R q.2 ∈ S then
    mean i j ν R [.site true (corner R q.1),.site true (corner R q.2),.pole false 0] else 0

theorem measurable_density (S : Finset Site) (R : ℕ) : Measurable (density i j ν S R) := by
  let f : Site × Site → ℝ := fun p => if p.1 ∈ S ∧ p.2 ∈ S then
    mean i j ν R [.site true p.1,.site true p.2,.pole false 0] else 0
  exact (measurable_of_countable f).comp
    (((measurable_corner R).comp measurable_fst).prodMk ((measurable_corner R).comp measurable_snd))

theorem density_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (S : Finset Site) (R : ℕ)
    (q : Space × Space) : 0 ≤ density i j ν S R q := by
  unfold density
  split_ifs
  · exact mean_triple_nonneg h hij _ _ _ _
  · rfl

theorem density_support {L R : ℕ} (hR : 1 ≤ R) {S : Finset Site} (hS : S ⊆ box (L * R))
    {q : Space × Space} (hq : density i j ν S R q ≠ 0) :
    q ∈ closedBall (0 : Space) (2 * L + 2) ×ˢ closedBall (0 : Space) (2 * L + 2) := by
  unfold density at hq
  split_ifs at hq with h
  · have h1 (x : Space) (hx : corner R x ∈ S) : x ∈ closedBall (0 : Space) (2 * L + 2) := by
      rw [mem_closedBall_zero_iff]
      have h2 := norm_corner_le hR x
      have h3 := norm_point_le hR (hS hx)
      have h4 : (2:ℝ) / R ≤ 2 := div_le_self two_pos.le (by exact_mod_cast hR)
      have h5 := norm_sub_norm_le x (point R (corner R x))
      rw [norm_sub_rev] at h5
      linarith
    exact ⟨h1 _ h.1,h1 _ h.2⟩
  · exact absurd rfl hq

/-- A double sum over sites as an integral over two points. -/
theorem sum_pair {R : ℕ} (hR : 1 ≤ R) (S : Finset Site) {F : Site → Site → ℝ}
    (h₁ : ∀ u ∉ S, ∀ v, F u v = 0) (h₂ : ∀ u, ∀ v ∉ S, F u v = 0)
    (hi : Integrable (fun q : Space × Space => F (corner R q.1) (corner R q.2))
      ((volume : Measure Space).prod volume)) :
    ∑ p ∈ S ×ˢ S, F p.1 p.2 =
      (R:ℝ)^6 * ∫ q, F (corner R q.1) (corner R q.2) ∂(volume : Measure Space).prod volume := by
  have h3 (u : Site) : ∑ v ∈ S, F u v = (R:ℝ)^3 * ∫ y, F u (corner R y) :=
    sum_eq_integral hR (h₂ u)
  rw [Finset.sum_product,sum_eq_integral (f := fun u => ∑ v ∈ S, F u v) hR fun z hz =>
    Finset.sum_eq_zero fun v _ => h₁ z hz v]
  simp only [h3]
  rw [integral_const_mul,integral_prod _ hi]
  ring

theorem sum_density {R : ℕ} (hR : 1 ≤ R) (S : Finset Site)
    (hi : Integrable (density i j ν S R) ((volume : Measure Space).prod volume)) :
    ∑ p ∈ S ×ˢ S, mean i j ν R [.site true p.1,.site true p.2,.pole false 0] =
      (R:ℝ)^6 * ∫ q, density i j ν S R q ∂(volume : Measure Space).prod volume := by
  let F (u v : Site) : ℝ := if u ∈ S ∧ v ∈ S then
    mean i j ν R [.site true u,.site true v,.pole false 0] else 0
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (sum_pair (F := F) hR S
    (fun u hu v => by simp [F,hu]) (fun u v hv => by simp [F,hv]) hi)
  simp only [F,ite_eq_left (Finset.mem_product.mp hp)]

theorem coefficient_upper (hb : Bounded i j ν) :
    ∃ b : ℝ, ∀ᶠ R : ℕ in atTop, coefficient i j ν R ≤ b := by
  have hc : Clear [Piece.well true 1 (1/16) 0,.well true 1 (1/4) 0,.pole false 0] := by
    have h1 : Clear [Piece.well true 1 (1/4) 0,.pole false 0] :=
      Kind.clear (p := 0) (by norm_num) (by rw [norm_zero]; norm_num) (.residue true false)
    refine ⟨fun a ha => ?_,List.pairwise_cons.mpr ⟨fun a ha => ?_,h1.2⟩⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact well_regular (by norm_num) (by rw [norm_zero]; norm_num)
      · exact h1.1 a ha
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      refine disjoint_left.mpr fun x hx hx' => ?_
      have h2 := well_region (by norm_num : (0:ℝ) < 1/16) 0 hx
      rcases ha with rfl | rfl
      · have h3 := (well_region (by norm_num : (0:ℝ) < 1/4) 0 hx').1
        have h4 := h2.2
        linarith
      · have h4 := h2.1
        rw [show x = 0 from hx',sub_self,norm_zero] at h4
        linarith
  obtain ⟨M,hM⟩ := hb.read hc
  refine ⟨M / 2,hM.mono fun R hR => ?_⟩
  rw [coefficient]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans hR) two_pos.le

theorem positive (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    (hb : Bounded i j ν) (hn : Null i j ν) (he : Expansion i j ν) : Positive i j ν := by
  obtain ⟨b,hb'⟩ := coefficient_upper hb
  obtain ⟨C₀,R₀,hrec⟩ := hr (5/2) (by norm_num)
  obtain ⟨a₀,c,L,ha₀,hc,hA⟩ := Growth.tensor_average h hij (by norm_num : (0:ℝ) ≤ 5/2)
    (by norm_num) C₀
  let a := min a₀ 1
  have ha : 0 < a := by positivity
  obtain ⟨M,hM,hbound⟩ := triple_bound h hij hr ha (min_le_right _ _)
  by_contra hcon
  have hsmall (k : ℕ) : ∃ R : ℕ, k ≤ R ∧ coefficient i j ν R < 1 / ((k:ℝ) + 1) := by
    by_contra! h1
    exact hcon ⟨1 / ((k:ℝ) + 1),b,by positivity,
      ((eventually_ge_atTop k).mono fun R hR => h1 R hR).and hb'⟩
  choose ρ hρ hcoef using hsmall
  have ht : Tendsto ρ atTop atTop := tendsto_atTop_mono hρ tendsto_id
  let μ := (volume : Measure Space).prod (volume : Measure Space)
  let T := closedBall (0 : Space) (2 * L + 2) ×ˢ closedBall (0 : Space) (2 * L + 2)
  have hT : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsub (R : ℕ) : shell a₀ L R ⊆ box (L * R) := Finset.filter_subset _ _
  have hgood : ∀ᶠ R : ℕ in atTop, ∀ q, ‖density i j ν (shell a₀ L R) R q‖ ≤
      T.indicator (fun _ => M) q := by
    filter_upwards [hbound,eventually_ge_atTop 1] with R h1 hR q
    rw [Real.norm_of_nonneg (density_nonneg h hij _ _ _)]
    by_cases h2 : density i j ν (shell a₀ L R) R q = 0
    · rw [h2]
      exact indicator_nonneg (fun _ _ => hM.le) _
    · rw [indicator_of_mem (density_support hR (hsub R) h2)]
      unfold density at h2 ⊢
      split_ifs at h2 ⊢ with h3
      · have h4 (x : Site) (hx : x ∈ shell a₀ L R) : a * R ≤ radius x :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
            (Finset.mem_filter.mp hx).2
        exact h1 _ _ (h4 _ h3.1) (h4 _ h3.2)
      · exact absurd rfl h2
  have hdom : Integrable (T.indicator fun _ => M) μ :=
    (continuous_const.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet
  have hint : ∀ᶠ R : ℕ in atTop, Integrable (density i j ν (shell a₀ L R) R) μ :=
    hgood.mono fun R hR => hdom.mono' (measurable_density _ _).aestronglyMeasurable (.of_forall hR)
  have hlow : ∀ᶠ R : ℕ in atTop, c ≤ ∫ q, density i j ν (shell a₀ L R) R q ∂μ := by
    filter_upwards [hA,hint,eventually_ge_atTop R₀,eventually_ge_atTop 1] with R h1 h2 h3 hR
    have h4 := h1 (hrec R h3)
    have hg : 0 < double i j ν R * axial i j ν R :=
      mul_pos (Growth.double_pos h hij R) (Growth.axial_pos h hij R)
    have hR' : (0:ℝ) < (R:ℝ)^6 := by positivity
    have h5 : ∑ p ∈ shell a₀ L R ×ˢ shell a₀ L R, triple i j ν 0 p.1 p.2 =
        double i j ν R * axial i j ν R * ((R:ℝ)^6 * ∫ q, density i j ν (shell a₀ L R) R q ∂μ) := by
      rw [← sum_density hR _ h2,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mean_triple h hij,mul_div_cancel₀ _ hg.ne']
    rw [h5] at h4
    have h6 : c * (double i j ν R * axial i j ν R * (R:ℝ)^6) ≤
        (∫ q, density i j ν (shell a₀ L R) R q ∂μ) * (double i j ν R * axial i j ν R * (R:ℝ)^6) := by
      linarith
    exact le_of_mul_le_mul_right h6 (mul_pos hg hR')
  have hlim : Tendsto (fun k => ∫ q, density i j ν (shell a₀ L (ρ k)) (ρ k) q ∂μ) atTop
      (𝓝 (∫ _, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun k => (measurable_density _ _).aestronglyMeasurable)
      ((ht.eventually hgood).mono fun k hk => .of_forall hk) hdom ?_
    filter_upwards [ae_generic] with q hq
    have h1 := (triple_point h hij hr hn he (fun a => (hq a).1) (fun a => (hq a).2.1)
      (fun a => (hq a).2.2)).comp ht
    let G := ‖q.1‖⁻¹ * ‖q.2‖⁻¹
    have hG : 0 ≤ G := by positivity
    have h2 : Tendsto (fun k : ℕ => 2 * (1 / ((k:ℝ) + 1)) * G) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)).mul_const G
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun k => density_nonneg h hij _ _ _) fun k => ?_
    have h4 : read i j ν [.spot true q.1,.spot true q.2,.pole false 0] (ρ k) =
        mean i j ν (ρ k) [.site true (corner (ρ k) q.1),.site true (corner (ρ k) q.2),
          .pole false 0] := by
      simp [read,Piece.atom,Atom.site,corner_zero]
    have h5 : density i j ν (shell a₀ L (ρ k)) (ρ k) q ≤
        read i j ν [.spot true q.1,.spot true q.2,.pole false 0] (ρ k) := by
      rw [h4]
      unfold density
      split_ifs
      · rfl
      · exact mean_triple_nonneg h hij _ _ _ _
    have h6 : 2 * coefficient i j ν (ρ k) * G ≤ 2 * (1 / ((k:ℝ) + 1)) * G := by
      have := (hcoef k).le
      gcongr
    simp only [Function.comp_apply]
    linarith
  rw [integral_zero] at hlim
  exact absurd (ge_of_tendsto hlim (ht.eventually hlow)) (not_le.mpr hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
