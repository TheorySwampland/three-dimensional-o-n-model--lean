module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Vanish

/-! The marked time on sets chosen after a prefix. The sites whose local readings are lost to the prefix form such a set, and its mean volume is paid by the loss after the complete path. The estimate for chosen sets therefore gives the calm of the marked time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ι : Type*} (𝒰 : Filter ι) (M : ι → Medium)

/-- A set in the ball, chosen from the radii left by a prefix, carries little marked time once its
mean relative volume is small. -/
def Chosen (ρ : ℝ) (σ τ : ∀ i, (M i).I → ℝ≥0∞) : Prop :=
  ∀ l φ, Windows l ρ → Window φ ρ → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ i in 𝒰,
    ∀ B : ((M i).I → ℝ) → Set (M i).I, Seen B → (∀ r, ∀ y ∈ B r, ‖(M i).place y‖ ≤ ρ) →
    mass (M i).graph (σ i) (l.map (M i).mark)
      (fun u r => (M i).size (B r) * leg (M i).graph (τ i) u r) (M i).q ≤ δ →
    part (M i).graph (σ i) (l.map (M i).mark) ((M i).mark φ) (τ i) B (M i).q ≤ ε

/-- The bounds of the loads and of the local readings, and the vanishing loss of the local readings
after a complete path. -/
structure Quiet (ρ : ℝ) (σ τ : ∀ i, (M i).I → ℝ≥0∞) : Prop where
  bounded : ∀ l, Windows l ρ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰,
    load (M i).graph (σ i) (l.map (M i).mark) (τ i) (M i).q ≤ C
  count : ∃ C : ℝ, ∀ᶠ i in 𝒰, (((M i).within ρ).card : ℝ) ≤ C * (M i).volume
  upper : ∀ f h, Window f ρ → Window h ρ → ∃ C : ℝ, ∀ᶠ i in 𝒰, ∀ y ∈ (M i).within ρ,
    (M i).one f (M i).q y + (M i).two f h (M i).q y ≤ C
  loss : ∀ f h, Window f ρ → Window h ρ → Tendsto (fun i =>
    final (M i).graph (σ i) [] (τ i) ((M i).lost ρ f h) (M i).q) 𝒰 (𝓝 0)

variable {𝒰 M} {ρ δ K : ℝ} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {f h φ : Space → ℝ} {l : List (Space → ℝ)}

private theorem share (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) : a/(b+1) * (b+1) ≤ a :=
  (ENNReal.div_mul_cancel (by simp) (by simp [hb])).le

/-- The sites of the ball with a loss larger than δ. -/
def faint (M : Medium) (ρ δ : ℝ) (f h : Space → ℝ) (r : M.I → ℝ) : Set M.I :=
  {y | ‖M.place y‖ ≤ ρ ∧ δ < M.drop f h r y}

section
variable (M : Medium) {r s : M.I → ℝ}

theorem continuous_drop (f h : Space → ℝ) (y : M.I) : Continuous fun r => M.drop f h r y :=
  (continuous_const.sub (M.continuous_one f y)).add (continuous_const.sub (M.continuous_two f h y))

theorem faint_seen (ρ δ : ℝ) (f h : Space → ℝ) : Seen (faint M ρ δ f h) := fun y =>
  (MeasurableSet.const _).inter (measurableSet_lt measurable_const (continuous_drop M f h y).measurable)

theorem drop_anti (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hs : 0 ≤ s) (hr : s ≤ r) (y : M.I) :
    M.drop f h r y ≤ M.drop f h s y :=
  add_le_add (sub_le_sub_left (M.one_mono hf hr y) _) (sub_le_sub_left (M.two_mono hf hh hs hr y) _)

/-- The loss of the local readings only grows along a path. -/
theorem lost_anti (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hs : 0 ≤ s) (hr : s ≤ r) :
    M.lost ρ f h r ≤ M.lost ρ f h s :=
  Finset.sum_le_sum fun y _ => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (drop_anti M hf hh hs hr y) M.volume_pos.le)

theorem drop_upper (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hr : 0 ≤ r) (y : M.I) :
    M.drop f h r y ≤ M.one f M.q y + M.two f h M.q y := by
  have h₁ : 0 ≤ M.one f r y := div_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hf _) (response_nonneg ..)) (mul_nonneg M.volume_pos.le M.unit_pos.le)
  have h₂ := M.two_nonneg hr hf hh y
  rw [Medium.drop]
  linarith only [h₁,h₂]

/-- The volume of the faint sites is paid by the loss. -/
theorem size_faint (hδ : 0 < δ) (r : M.I → ℝ) :
    M.size (faint M ρ δ f h r) ≤ ENNReal.ofReal (1/δ) * M.lost ρ f h r := by
  have hs : M.size (faint M ρ δ f h r) =
      ∑ y ∈ M.within ρ, (faint M ρ δ f h r).indicator (fun _ => ENNReal.ofReal (1/M.volume)) y :=
    (Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
      Set.indicator_of_notMem (fun hn : y ∈ faint M ρ δ f h r => hy (M.mem_within.mpr hn.1)) _).symm
  rw [hs,Medium.lost,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ faint M ρ δ f h r
  · rw [Set.indicator_of_mem hy,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hV := M.volume_pos
    rw [div_mul_div_comm,one_mul]
    refine (div_le_div_iff₀ hV (mul_pos hδ hV)).mpr ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hy.2.le hV.le
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-- The loss in the ball is bounded when the initial readings are. -/
theorem lost_upper (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hr : 0 ≤ r) {C D : ℝ} (hC : 0 ≤ C)
    (hu : ∀ y ∈ M.within ρ, M.one f M.q y + M.two f h M.q y ≤ C)
    (hn : ((M.within ρ).card:ℝ) ≤ D * M.volume) : M.lost ρ f h r ≤ ENNReal.ofReal (D*C) := by
  have hV := M.volume_pos
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (C/M.volume)) fun y hy =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((drop_upper M hf hh hr y).trans (hu y hy))
      hV.le)).trans ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc',div_le_iff₀ hV]
  have := mul_le_mul_of_nonneg_right hn hC
  linarith only [this]

/-- One weighted mark is split at the loss δ. -/
theorem fade_split (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hφ : Window φ ρ)
    (hu : ∀ y ∈ M.within ρ, M.one f M.q y + M.two f h M.q y ≤ K) (τ : M.I → ℝ≥0∞) (u : M.I)
    (hr : 0 ≤ r) : M.fade φ f h τ u r ≤
      ENNReal.ofReal δ * ∑ y, M.mark φ y * beat M.graph τ u y r + ENNReal.ofReal K *
        ∑ y, (faint M ρ δ f h r).indicator (fun y => M.mark φ y * beat M.graph τ u y r) y := by
  rw [Medium.fade,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : ‖M.place y‖ ≤ ρ
  · by_cases hd : δ < M.drop f h r y
    · rw [Set.indicator_of_mem (show y ∈ faint M ρ δ f h r from ⟨hy,hd⟩)]
      exact le_add_of_le_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        ((drop_upper M hf hh hr y).trans (hu y (M.mem_within.mpr hy)))) _)
    · exact le_add_of_le_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (not_lt.mp hd)) _)
  · have hz : M.mark φ y = 0 := by
      rw [Medium.mark,hφ.outside _ (not_le.mp hy),zero_div,ENNReal.ofReal_zero]
    rw [hz,zero_mul,mul_zero]
    exact zero_le
end

/-- The products of clocks are bounded. -/
theorem Quiet.total (hq : Quiet 𝒰 M ρ σ τ) (hl : Windows l ρ) :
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
      obtain ⟨D,hD,hd⟩ := hq.bounded m (h m List.mem_cons_self)
      refine ⟨D+C,ENNReal.add_ne_top.mpr ⟨hD,hC⟩,?_⟩
      filter_upwards [hc,hd] with i h₁ h₂
      rw [List.map_cons,List.sum_cons]
      exact add_le_add h₂ h₁
  obtain ⟨C,hC,hc⟩ := hp l.permutations fun m hm => hl.perm (List.mem_permutations.mp hm)
  refine ⟨C,hC,hc.mono fun i hi => ?_⟩
  rw [final_total _ (M i).nonneg,← List.map_permutations,List.map_map]
  exact hi

/-- The loss vanishes with any clocks on the path. -/
theorem Quiet.loss_marked (hq : Quiet 𝒰 M ρ σ τ) (hl : Windows l ρ) (hf : Window f ρ)
    (hh : Window h ρ) : Tendsto (fun i => final (M i).graph (σ i) (l.map (M i).mark) (τ i)
      ((M i).lost ρ f h) (M i).q) 𝒰 (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := hq.total (l := l ++ l) fun φ hφ => (List.mem_append.mp hφ).elim (hl φ) (hl φ)
  obtain ⟨C,hC⟩ := hq.upper f h hf hh
  obtain ⟨D,hD⟩ := hq.count
  let B := ENNReal.ofReal (D*max C 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε' : ε/2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨θ,hθ,hθA⟩ : ∃ θ : ℝ≥0∞, (θ ≠ 0 ∧ θ ≠ ⊤) ∧ θ * A ≤ ε/2 := by
    refine ⟨min 1 (ε/2/(A+1)),⟨(lt_min one_pos (ENNReal.div_pos hε' (by simp [hA]))).ne',
      (min_lt_of_left_lt ENNReal.one_lt_top).ne⟩,?_⟩
    calc _ ≤ ε/2/(A+1) * (A+1) := mul_le_mul' (min_le_right _ _) le_self_add
      _ ≤ _ := share _ hA
  have hz := ENNReal.Tendsto.const_mul (a := θ⁻¹*B) (hq.loss f h hf hh)
    (.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hθ.1) ENNReal.ofReal_ne_top))
  rw [mul_zero,ENNReal.tendsto_nhds_zero] at hz
  filter_upwards [ha,hC,hD,hz (ε/2) (pos_iff_ne_zero.mpr hε')] with i h₁ h₂ h₃ h₄
  have hm := (M i).measurable_lost (ρ := ρ) f h
  refine (final_split (M i).graph (M i).nonneg (l.map (M i).mark) hm hθ.1 hθ.2).trans ?_
  rw [← ENNReal.add_halves ε]
  refine add_le_add ((mul_le_mul_right (by rwa [List.map_append] at h₁) θ).trans hθA) (le_trans ?_ h₄)
  rw [mul_assoc,← final_scale _ hm]
  refine mul_le_mul_right (final_mono _ (M i).nonneg fun r hr _ => mul_le_mul_left ?_ _) _
  exact lost_upper (M i) hf.nonneg hh.nonneg hr (le_max_right _ _)
    (fun y hy => (h₂ y hy).trans (le_max_left _ _)) h₃

/-- The estimate for chosen sets gives the calm of the marked time. -/
theorem Chosen.calm (hc : Chosen 𝒰 M ρ σ τ) (hq : Quiet 𝒰 M ρ σ τ) : Calm 𝒰 M ρ σ τ where
  fixed l φ hl hφ ε hε := by
    obtain ⟨δ,hδ,hd⟩ := hc l φ hl hφ ε hε
    obtain ⟨C,hC,hb⟩ := hq.bounded l hl
    refine ⟨δ/(C+1),ENNReal.div_ne_zero.mpr ⟨hδ,by simp [hC]⟩,?_⟩
    filter_upwards [hd,hb] with i h₁ h₂ T hT hs
    rw [← part_fixed _ (M i).nonneg]
    refine h₁ (fun _ => T) (fun y => MeasurableSet.const _) (fun _ => hT) ?_
    rw [mass_scale _ (measurable_leg _ _)]
    calc _ ≤ δ/(C+1) * (C+1) := mul_le_mul' hs (h₂.trans le_self_add)
      _ ≤ δ := share _ hC
  faded l w φ f h hl hw hφ hf hh := by
    have hL : Windows (l ++ [w]) ρ := hl.append (Windows.single hw)
    obtain ⟨A,hA,ha⟩ := hq.bounded (l ++ [w] ++ [φ]) (hL.append (Windows.single hφ))
    obtain ⟨C,hC⟩ := hq.upper f h hf hh
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε' : ε/2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    obtain ⟨δ,hδ,hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * A ≤ ε/2 := by
      let θ := min 1 (ε/2/(A+1))
      have h₀ : θ ≠ 0 := (lt_min one_pos (ENNReal.div_pos hε' (by simp [hA]))).ne'
      have h₁ : θ ≠ ⊤ := (min_lt_of_left_lt ENNReal.one_lt_top).ne
      refine ⟨θ.toReal,ENNReal.toReal_pos h₀ h₁,?_⟩
      rw [ENNReal.ofReal_toReal h₁]
      calc _ ≤ ε/2/(A+1) * (A+1) := mul_le_mul' (min_le_right _ _) le_self_add
        _ ≤ _ := share _ hA
    let D := ENNReal.ofReal C
    obtain ⟨η,hη,he⟩ := hc (l ++ [w]) φ hL hφ (ε/2/(D+1))
      (ENNReal.div_ne_zero.mpr ⟨hε',by simp [D]⟩)
    have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1/δ)) (hq.loss_marked hL hf hh)
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero,ENNReal.tendsto_nhds_zero] at hz
    filter_upwards [ha,hC,he,hz η (pos_iff_ne_zero.mpr hη)] with i h₁ h₂ h₃ h₄
    set g := (M i).graph
    set L := (l ++ [w]).map (M i).mark
    have m₁ (u) : Measurable fun r => ∑ y, (M i).mark φ y * beat g (τ i) u y r :=
      measurable_beats g _ _ u
    have m₂ := measurable_part g (faint_seen (M i) ρ δ f h) ((M i).mark φ) (τ i)
    have hp : part g (σ i) L ((M i).mark φ) (τ i) (faint (M i) ρ δ f h) (M i).q ≤ ε/2/(D+1) := by
      refine h₃ _ (faint_seen (M i) ρ δ f h) (fun r y hy => hy.1) (le_trans ?_ h₄)
      have hm := (M i).measurable_lost (ρ := ρ) f h
      refine le_trans ?_ (mul_le_mul_right (mass_final g (M i).nonneg fun r s hs hr _ =>
        lost_anti (M i) hf.nonneg hh.nonneg hs hr) _)
      rw [← mass_scale g (Φ := fun u r => (M i).lost ρ f h r * leg g (τ i) u r)
        fun u => hm.mul (measurable_leg g (τ i) u)]
      refine mass_mono g (M i).nonneg fun u r _ _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (size_faint (M i) hδ r) _
    calc _ ≤ mass g (σ i) L (fun u r => ENNReal.ofReal δ * ∑ y, (M i).mark φ y * beat g (τ i) u y r +
          D * ∑ y, (faint (M i) ρ δ f h r).indicator (fun y => (M i).mark φ y * beat g (τ i) u y r) y)
            (M i).q := mass_mono g (M i).nonneg fun u r hr _ =>
              fade_split (M i) hf.nonneg hh.nonneg hφ h₂ (τ i) u hr
      _ = ENNReal.ofReal δ * load g (σ i) (L ++ [(M i).mark φ]) (τ i) (M i).q +
          D * part g (σ i) L ((M i).mark φ) (τ i) (faint (M i) ρ δ f h) (M i).q := by
        rw [mass_add g fun u => (m₁ u).const_mul _,mass_scale g m₁,mass_scale g m₂,
          load_append g (M i).nonneg]
        rfl
      _ ≤ ε/2 + D * (ε/2/(D+1)) := by
        refine add_le_add ((mul_le_mul_right ?_ _).trans hδA) (mul_le_mul_right hp _)
        rwa [List.map_append,List.map_cons,List.map_nil] at h₁
      _ ≤ ε/2 + ε/2 := by
        refine add_le_add_right ?_ _
        rw [mul_comm]
        exact (mul_le_mul_right le_self_add _).trans (share _ ENNReal.ofReal_ne_top)
      _ = ε := ENNReal.add_halves ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end