module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Read
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Peel

/-! Choose one free box at every scale for countably many windows. All box readings at sites in a fixed range then share their limits with the free state, and the windows form admissible sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label)
open Harmonic.Spatial (point)
open Signed (Sequence)
open scoped Topology
variable {P ι κ J : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η M δ : ℝ}
  {L : ℕ} {A π : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {p : κ → Point 2 → ℝ}

theorem common_boxes [Countable J] (hv : Tendsto v U atTop) (Ω : J → ι → Finset Site) :
    ∃ Λ₀ : ι → Finset Site, ∀ j, ∀ᶠ i in U, Ω j i ⊆ Λ₀ i := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨fun _ => ∅,fun j => hJ.elim j⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat J
  obtain ⟨Λ₀,h⟩ := common hv fun k => Ω (f k)
  exact ⟨Λ₀,fun j => by obtain ⟨k,rfl⟩ := hf j; exact h k⟩

/-- Box readings with one fixed site share the limits of the free state. -/
theorem reading_boxes [Fintype κ] [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν) (hv : Tendsto v U atTop)
    (hp : ∀ k, Bump (p k) M L) (q : κ ⊕ Unit → Label) (R : ℕ) : ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site,
      (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → ∀ (S : Type) (g : Filter S) (m : S → ι), Tendsto m g U →
        ∀ x : ∀ i, ↥(Λ (m i)), (∀ᶠ i in g, (x i).val ∈ box (R*2^(v (m i)))) → ∀ c : ℝ,
          Tendsto (fun i => smear ν (v (m i)) p q fun _ => (x i).val) g (𝓝 c) → Tendsto (fun i =>
            reading (Λ (m i)) ν (v (m i)) p q (fun _ => x i)/Harmonic.norm ν (2^(v (m i))) (q ∘ Sum.inr)) g (𝓝 c) := by
  obtain ⟨Λ₀,h⟩ := boxes hv (fun k i Λ => ∀ x : ↥Λ, x.val ∈ box (R*2^(v i)) → |reading Λ ν (v i) p q (fun _ => x)/
    Harmonic.norm ν (2^(v i)) (q ∘ Sum.inr)-smear ν (v i) p q (fun _ => x.val)| ≤ 1/((k:ℝ)+1)) fun k =>
      .of_forall fun i => by
        have := (Finset.eventually_all (box (R*2^(v i)))).mpr fun x₀ _ => reading_limit (n := v i) hν hp (q := q)
          (fun _ => x₀) (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)
        filter_upwards [this] with Λ hΛ x hx
        exact hΛ x.val hx (fun _ => x) fun _ => rfl
  refine ⟨Λ₀,fun Λ hΛ S g m hm x hx c hc => ?_⟩
  have hd : Tendsto (fun i => reading (Λ (m i)) ν (v (m i)) p q (fun _ => x i)/Harmonic.norm ν (2^(v (m i))) (q ∘ Sum.inr) -
      smear ν (v (m i)) p q fun _ => (x i).val) g (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hm.eventually (h k),hm.eventually hΛ,hx] with i h₁ h₂ h₃
    rw [Real.dist_eq,sub_zero]
    exact (h₁ _ h₂ (x i) h₃).trans_lt hk
  have := hd.add hc
  rw [zero_add] at this
  exact this.congr fun i => sub_add_cancel _ _

/-- Box readings without a fixed site share the limits of the free state. -/
theorem free_boxes [Fintype κ] [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν) (hv : Tendsto v U atTop)
    (hp : ∀ k, Bump (p k) M L) (q : κ ⊕ Empty → Label) {c : ℝ}
    (hc : Tendsto (fun i => smear ν (v i) p q Empty.elim) U (𝓝 c)) : ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site,
      (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → Tendsto (fun i => reading (Λ i) ν (v i) p q Empty.elim) U (𝓝 c) := by
  obtain ⟨Λ₀,h⟩ := boxes hv (fun k i Λ => |reading Λ ν (v i) p q Empty.elim -
    smear ν (v i) p q Empty.elim| ≤ 1/((k:ℝ)+1)) fun k => .of_forall fun i => by
      have hn : Harmonic.norm ν (2^(v i)) (q ∘ Sum.inr) = 1 := by simp [Harmonic.norm,Harmonic.scale]
      filter_upwards [reading_limit (n := v i) hν hp (q := q) (Empty.elim : Empty → Site)
        (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)] with Λ hΛ
      have := hΛ Empty.elim fun i => i.elim
      rwa [hn,div_one] at this
  refine ⟨Λ₀,fun Λ hΛ => ?_⟩
  have hd : Tendsto (fun i => reading (Λ i) ν (v i) p q Empty.elim-smear ν (v i) p q Empty.elim) U (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [h k,hΛ] with i h₁ h₂
    rw [Real.dist_eq,sub_zero]
    exact (h₁ _ h₂).trans_lt hk
  have := hd.add hc
  rw [zero_add] at this
  exact this.congr fun i => sub_add_cancel _ _

/-- The free legs in the box converge to the pairing of the windows. -/
theorem pairing_boxes {η : ℝ} (h : Harmonic.Limit.Joint ν η U v) (hη : 0 ≤ η) {a b : Point 2 → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hA : Bump a M L) (hB : Bump b M L) : ∃ Λ₀ : ι → Finset Site,
      ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
        Tendsto (fun i => legBox (Λ i) ν (v i) a b) U (𝓝 (pairing ν (U:Filter ι) v a b)) := by
  obtain ⟨Λ₀,h₀⟩ := boxes h.grows (fun k i Λ => |legBox Λ ν (v i) a b-legPair ν (v i) a b| ≤ 1/((k:ℝ)+1)) fun k =>
    .of_forall fun i => (Metric.tendsto_nhds.mp (legBox_limit h.free (v i) hA.support hB.support) _
      (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)).mono fun Λ hΛ => by rw [Real.dist_eq] at hΛ; exact hΛ.le
  refine ⟨Λ₀,fun Λ hΛ => ?_⟩
  have hd : Tendsto (fun i => legBox (Λ i) ν (v i) a b-legPair ν (v i) a b) U (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [h₀ k,hΛ] with i h₁ h₂
    rw [Real.dist_eq,sub_zero]
    exact (h₁ _ h₂).trans_lt hk
  have := hd.add (legPair_limit h hη ha hb (Nat.cast_nonneg L) hA.support hB.support).2
  rw [zero_add] at this
  exact this.congr fun i => sub_add_cancel _ _

/-- The lattice mean of a continuous window converges to its integral in large boxes. -/
theorem sum_limit (hv : Tendsto v U atTop) {π : Point 2 → ℝ} (hc : Continuous π) (hπ : Bump π M L)
    {Λ : ι → Finset Site} (hΛ : ∀ᶠ i in U, box (L*2^(v i)) ⊆ Λ i) :
      Tendsto (fun i => (∑ x : ↥(Λ i), π (point (v i) x.val))/((2:ℝ)^(v i))^3) U (𝓝 (∫ X, π X)) := by
  have hsum (n : ℕ) (Λ : Finset Site) (hΛ : box (L*2^n) ⊆ Λ) :
      (∑ x : ↥Λ, π (point n x.val))/((2:ℝ)^n)^3 = ∫ X, π (point n (Harmonic.Spatial.index n X)) := by
    have hg := (grid_integral (κ := Unit) n (fun x => π (point n (x ()))) (Λ.map (Equiv.funUnique Unit Site).symm.toEmbedding)
      fun x hx => by
        by_contra hne
        refine hx (Finset.mem_map_equiv.mpr (hΛ (hπ.lattice (n := n) ?_)))
        exact hne).2
    rw [Finset.sum_map,Fintype.card_unit,pow_one] at hg
    rw [← integral_unit fun X => π (point n (Harmonic.Spatial.index n X))]
    refine Eq.trans ?_ hg.symm
    rw [div_eq_inv_mul,← Finset.sum_coe_sort Λ]
    rfl
  have hlim : Tendsto (fun n : ℕ => ∫ X, π (point n (Harmonic.Spatial.index n X))) atTop (𝓝 (∫ X, π X)) := by
    refine tendsto_integral_of_dominated_convergence ((Metric.closedBall (0:Point 2) ((L:ℝ)+1)).indicator fun _ => M)
      (fun n => ?_) ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall)
      (fun n => .of_forall fun X => ?_) (.of_forall fun X => ?_)
    · exact (hc.measurable.comp ((measurable_of_countable (point n)).comp (measurable_index n))).aestronglyMeasurable
    · by_cases hX : π (point n (Harmonic.Spatial.index n X)) = 0
      · rw [hX,norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hπ.scale_nonneg) X
      have h₁ := hπ.support _ hX
      have h₂ := (Harmonic.Volume.snap n X).trans
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)) : Harmonic.Spatial.unit n ≤ 1)
      have h₃ := norm_sub_norm_le X (point n (Harmonic.Spatial.index n X))
      rw [norm_sub_rev] at h₃
      change ‖point n (Harmonic.Spatial.index n X)-X‖ ≤ 1 at h₂
      rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (by linarith only [h₁,h₂,h₃])),
        Real.norm_of_nonneg (hπ.nonneg _)]
      exact hπ.upper _
    · exact (hc.tendsto X).comp (Harmonic.Spatial.grid_limit tendsto_id tendsto_const_nhds)
  refine (hlim.comp hv).congr' ?_
  filter_upwards [hΛ] with i hi
  exact (hsum (v i) (Λ i) hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
