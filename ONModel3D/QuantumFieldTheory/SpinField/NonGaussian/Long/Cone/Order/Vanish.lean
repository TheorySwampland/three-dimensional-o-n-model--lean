module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Thin

/-! The marked time on the far sites vanishes in both directions. A far site after a prefix is a far site of the initial radii, which form a fixed small set, or its local readings were lost to the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h k κ φ w : Space → ℝ} {α ρ η : ℝ}
  {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

/-- The products of clocks have bounded loads. -/
theorem Way.total (hσ : Way 𝒰 M ρ σ τ) (hl : Windows l ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰, final (M i).graph (σ i) [] (τ i)
      (tally (l.map (M i).mark) (M i).q) (M i).q ≤ C := by
  have hp : ∀ L : List (List (Space → ℝ)), (∀ m ∈ L, Windows m ρ) → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ᶠ i in 𝒰, (L.map fun m => load (M i).graph (σ i) (m.map (M i).mark) (τ i) (M i).q).sum ≤ C := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0,ENNReal.zero_ne_top,.of_forall fun _ => le_rfl⟩
    | cons m L ih =>
      intro h
      obtain ⟨C,hC,hc⟩ := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
      obtain ⟨D,hD,hd⟩ := hσ.bounded m (h m List.mem_cons_self)
      refine ⟨D+C,ENNReal.add_ne_top.mpr ⟨hD,hC⟩,?_⟩
      filter_upwards [hc,hd] with i h₁ h₂
      rw [List.map_cons,List.sum_cons]
      exact add_le_add h₂ h₁
  obtain ⟨C,hC,hc⟩ := hp l.permutations fun m hm => hl.perm (List.mem_permutations.mp hm)
  refine ⟨C,hC,hc.mono fun i hi => ?_⟩
  rw [final_total _ (M i).nonneg,← List.map_permutations,List.map_map]
  exact hi

/-- The products of clocks have bounded readings. -/
theorem Start.total (hσ : Start 𝒰 M ρ σ) (hl : Windows l ρ) (hf : Window f ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰, final (M i).graph (σ i) [] ((M i).raw f)
      (tally (l.map (M i).mark) (M i).q) (M i).q ≤ C := by
  obtain ⟨τ,hτ,D,hD,hd⟩ := hσ.ahead f hf
  obtain ⟨C,hC,hc⟩ := hτ.total hl
  refine ⟨D*C,ENNReal.mul_ne_top hD hC,hc.mono fun i hi => ?_⟩
  rw [final_total _ (M i).nonneg] at hi ⊢
  have hs : ∀ L : List (List ((M i).I → ℝ≥0∞)), (L.map fun m => load (M i).graph (σ i) m
      ((M i).raw f) (M i).q).sum ≤ D * (L.map fun m => load (M i).graph (σ i) m (τ i) (M i).q).sum := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact add_le_add (load_scale _ (M i).nonneg (hd i)) ih
  exact (hs _).trans (mul_le_mul_right hi _)

theorem fade_nil {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    {σ : I → ℝ≥0∞} {q : I → ℝ} {Φ : I → Reading I} (h : ∀ u, Φ u q = 0) : mass g σ [] Φ q = 0 := by
  rw [mass_nil]
  exact Finset.sum_eq_zero fun a _ => by rw [h,mul_zero]

theorem Way.fade (hσ : Way 𝒰 M ρ σ τ) (hl : Windows l ρ) (hφ : Window φ ρ) (hf : Window f ρ)
    (hh : Window h ρ) : Below 𝒰 (fun i => mass (M i).graph (σ i) (l.map (M i).mark)
      ((M i).fade φ f h (τ i)) (M i).q) fun _ => 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l,w,rfl⟩
  · refine .of_le (.of_forall fun i => (fade_nil _ fun u => ?_).le)
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [(M i).drop_self,ENNReal.ofReal_zero,zero_mul]
  · rw [List.concat_eq_append] at hl ⊢
    exact below_zero.mpr (hσ.faded l w φ f h (fun ψ hψ => hl ψ (List.mem_append_left _ hψ))
      (hl w (List.mem_append_right _ (List.mem_singleton_self w))) hφ hf hh)

/-- The time on the far sites after a prefix. -/
theorem part_far (M : Medium) {σ τ : M.I → ℝ≥0∞} (l : List (M.I → ℝ≥0∞)) (hη : 0 < η)
    (hκ : ∀ x, 0 ≤ κ x) (hf : ∀ x, 0 ≤ f x) :
    part M.graph σ l (M.mark φ) τ (M.far G α ρ η κ f) M.q ≤
      load M.graph σ (l ++ [(M.far G α ρ (η/2) κ f M.q).indicator (M.mark φ)]) τ M.q +
        ENNReal.ofReal (2/η) * ((mass M.graph σ l (M.fade φ κ κ τ) M.q +
          mass M.graph σ l (M.fade φ κ f τ) M.q) + mass M.graph σ l (M.fade φ f f τ) M.q) := by
  have m₁ (a b : Space → ℝ) (u : M.I) := M.measurable_fade φ a b τ u
  have m₂ (u : M.I) : Measurable fun r => M.fade φ κ κ τ u r + M.fade φ κ f τ u r :=
    (m₁ κ κ u).add (m₁ κ f u)
  have m₃ (u : M.I) : Measurable fun r => M.fade φ κ κ τ u r + M.fade φ κ f τ u r +
      M.fade φ f f τ u r := (m₂ u).add (m₁ f f u)
  have m₄ (u : M.I) : Measurable fun r => ∑ y, (M.far G α ρ (η/2) κ f M.q).indicator
      (fun y => M.mark φ y * beat M.graph τ u y r) y :=
    measurable_part M.graph (B := fun _ => M.far G α ρ (η/2) κ f M.q)
      (fun y => MeasurableSet.const _) (M.mark φ) τ u
  rw [← part_fixed M.graph M.nonneg,← mass_add _ (m₁ κ κ),← mass_add _ m₂,← mass_scale _ m₃,part,part,
    ← mass_add _ m₄]
  refine mass_mono _ M.nonneg fun u r hr hq => ?_
  simp only [Medium.fade,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ M.far G α ρ η κ f r
  · rw [Set.indicator_of_mem hy]
    by_cases hy' : y ∈ M.far G α ρ (η/2) κ f M.q
    · rw [Set.indicator_of_mem hy']
      exact le_self_add
    · refine le_add_of_le_right ?_
      rw [← add_mul,← add_mul,← mul_assoc]
      refine le_mul_of_one_le_left' ?_
      have hd := M.far_drop hκ hf hr hq hy hy'
      have hk {t : ℝ} (ht : η/2 < t) : 1 ≤ ENNReal.ofReal (2/η) * ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal,div_mul_eq_mul_div,
          le_div_iff₀ hη]
        linarith only [ht]
      rcases hd with h | h | h
      · exact (hk h).trans (mul_le_mul_right (le_self_add.trans le_self_add) _)
      · exact (hk h).trans (mul_le_mul_right (le_add_self.trans le_self_add) _)
      · exact (hk h).trans (mul_le_mul_right le_add_self _)
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-- Far sites carry no time after a prefix of the way. -/
theorem Way.far (hσ : Way 𝒰 M ρ σ τ) (hM : Flat 𝒰 M G α ρ) (hl : Windows l ρ) (hφ : Window φ ρ)
    (hκ : Window κ ρ) (hf : Window f ρ) (hη : 0 < η) : Below 𝒰 (fun i => part (M i).graph (σ i)
      (l.map (M i).mark) ((M i).mark φ) (τ i) ((M i).far G α ρ η κ f) (M i).q) fun _ => 0 := by
  refine Below.trans (.of_le (.of_forall fun i =>
    part_far (M i) (l.map (M i).mark) hη hκ.nonneg hf.nonneg)) (Below.zero_add ?_
      (Below.zero_mul ENNReal.ofReal_ne_top (((hσ.fade hl hφ hκ hκ).zero_add
        (hσ.fade hl hφ hκ hf)).zero_add (hσ.fade hl hφ hf hf))))
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hσ.fixed l φ hl hφ ε hε
  have hz : Below 𝒰 (fun i => (M i).size ((M i).far G α ρ (η/2) κ f (M i).q)) fun _ => 0 := by
    refine Below.trans (.of_le (.of_forall fun i => (M i).size_far (half_pos hη) κ f _))
      (Below.zero_mul ENNReal.ofReal_ne_top ?_)
    exact ((below_zero.mpr (hM.flat κ κ hκ hκ)).zero_add
      (below_zero.mpr (hM.flat κ f hκ hf))).zero_add (below_zero.mpr (hM.flat f f hf hf))
  filter_upwards [hd,hz δ hδ] with i h₁ h₂
  rw [zero_add] at h₂ ⊢
  exact h₁ _ (fun _ hy => hy.1) h₂

/-- Far sites carry no marked time on the way to a window. -/
theorem Start.far_ahead (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ)
    (hl : Windows l ρ) (hφ : Window φ ρ) (hk : Window k ρ) (hκ : Window κ ρ) (hf : Window f ρ)
    (hη : 0 < η) : Below 𝒰 (fun i => part (M i).graph (σ i) (l.map (M i).mark) ((M i).mark φ)
      ((M i).raw k) ((M i).far G α ρ η κ f) (M i).q) fun _ => 0 := by
  obtain ⟨τ,hτ,D,hD,hd⟩ := hσ.ahead k hk
  exact Below.trans (.of_le (.of_forall fun i => part_scale _ (M i).nonneg ((M i).seen_far κ f)
    (hd i))) (Below.zero_mul hD (hτ.far hM hl hφ hκ hf hη))

/-- Far sites carry no marked time on the way back to the start weight. -/
theorem Start.far_behind (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ)
    (hl : Windows l ρ) (hφ : Window φ ρ) (hk : Window k ρ) (hκ : Window κ ρ) (hf : Window f ρ)
    (hη : 0 < η) : Below 𝒰 (fun i => part (M i).graph ((M i).raw k) (l.map (M i).mark)
      ((M i).mark φ) (σ i) ((M i).far G α ρ η κ f) (M i).q) fun _ => 0 := by
  obtain ⟨τ,hτ,D,hD,hd⟩ := hσ.behind k hk
  exact Below.trans (.of_le (.of_forall fun i => part_scale _ (M i).nonneg ((M i).seen_far κ f)
    (hd i))) (Below.zero_mul hD (hτ.far hM hl hφ hκ hf hη))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
