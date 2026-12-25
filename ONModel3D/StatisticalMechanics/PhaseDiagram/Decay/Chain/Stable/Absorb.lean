module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Local

/-! A label close to a base point is taken there, items 5 and 7 of decay-vanish.md, section four.
Its contractions at other base points and at labels carry a factor `δ`. Words without such labels
are the words with windows of a fixed scale. All weighted readings are bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Asymptotics
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {L : ℕ}
  {T T' : List Cell} {x y : Cell} {s : Bool}

/-- A word of base points is read with windows of any fixed scale. -/
theorem reading_base (hn : Null i j ν) (h0 : ∀ x ∈ T, x.rank = 0) {ε r : ℝ}
    (hε : 0 < ε) (hr : 2 * ε ≤ r) (hV : Placed L r (place T 0)) :
    Tendsto (fun q => reading i j ν L T q - read i j ν (spell L ε (place T 0)) q.2) near (𝓝 0) := by
  have h1 (δ : ℝ) : place T δ = place T 0 := List.map_congr_left fun x hx => by
    rw [point_zero (h0 x hx),point_zero (h0 x hx)]
  have h2 (δ : ℝ) : price T δ = 1 := List.prod_eq_one fun a ha => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    simp [Cell.cost,h0 x hx]
  refine near_limit ?_
  have h3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 128 * ε :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h3,self_mem_nhdsWithin] with δ h4 h5
  have h6 := spell_scale hn (ε := δ / 128) (ε₀ := ε) (div_pos h5 (by norm_num)) (by linarith) hr hV
  refine h6.congr fun R => ?_
  simp only [reading,h1,h2,one_mul]

/-- The relative weight of a contraction. -/
def ratio (x y : Cell) (δ : ℝ) : ℝ := x.cost δ * ‖x.point δ - y.point δ‖⁻¹

theorem ratio_far (hx : x.rank ≠ 0) (hb : x.base ≠ y.base) :
    Tendsto (fun q : ℝ × ℕ => ratio x y q.1) near (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => ‖x.point δ - y.point δ‖⁻¹) (𝓝 0) (𝓝 ‖x.base - y.base‖⁻¹) := by
    have h2 : Continuous fun δ : ℝ => ‖x.point δ - y.point δ‖ :=
      ((continuous_point x).sub (continuous_point y)).norm
    have h3 := h2.tendsto 0
    simp only [Cell.point,zero_mul,zero_smul,add_zero] at h3
    exact h3.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb))
  have h4 := (cost_small hx).mul (h1.comp (near_fst.mono_right nhdsWithin_le_nhds))
  rw [zero_mul] at h4
  exact h4

theorem ratio_near (hx : x.rank ≠ 0) (hr : x.rank ≠ y.rank) (hb : x.base = y.base) {δ : ℝ}
    (hδ : 0 < δ) : ratio x y δ = x.rank * |(x.rank:ℝ) - y.rank|⁻¹ := by
  have h1 : (x.rank:ℝ) - y.rank ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have h2 : ‖x.point δ - y.point δ‖ = δ * |(x.rank:ℝ) - y.rank| * ‖diagonal‖ := by
    rw [Cell.point,Cell.point,hb,add_sub_add_left_eq_sub,← sub_smul,← mul_sub,norm_smul,
      Real.norm_eq_abs,abs_mul,abs_of_pos hδ]
  have h3 := norm_diagonal_pos.ne'
  have h4 := abs_ne_zero.mpr h1
  rw [ratio,h2,Cell.cost,ite_eq_right hx]
  field_simp

theorem ratio_tame (hx : x.rank ≠ 0) (hr : x.rank ≠ y.rank) :
    Tame fun q : ℝ × ℕ => ratio x y q.1 := by
  by_cases hb : x.base = y.base
  · refine Tame.of_small (c := x.rank * |(x.rank:ℝ) - y.rank|⁻¹)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [near_fst.eventually self_mem_nhdsWithin] with q hq
    exact (ratio_near hx hr hb hq).symm
  · exact Tame.of_small (ratio_far hx hb)

/-- The expansion of a label close to a base point. -/
theorem reading_expand (he : Expansion i j ν) (h : Good L (x :: T)) (hx : x.kind = .single s) :
    Tendsto (fun q => reading i j ν L (x :: T) q -
      (T.map fun y => ratio x y q.1 * pull i j ν L s y T q).sum) near (𝓝 0) := by
  refine near_limit (h.fit.mono fun δ hf => ?_)
  have hf' : Fit L T δ := ⟨hf.1,fun y hy => hf.2.1 y (List.mem_cons_of_mem _ hy),fun y hy z hz =>
    hf.2.2 y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)⟩
  have h1 := spell_expand he (ε := δ / 128) (r := δ / 16) (by linarith [hf.1]) (by linarith)
    (Fit.placed h.tail hf') (u := x.point δ) (fun v hv => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact Fit.apart_head h hf hy) (Fit.axis h hf) (hf.2.1 x List.mem_cons_self) s
  have h2 := h1.const_mul (x.cost δ * price T δ)
  rw [mul_zero] at h2
  refine h2.congr fun R => ?_
  have h3 : spell L (δ / 128) (place (x :: T) δ) =
      .spot s (x.point δ) :: spell L (δ / 128) (place T δ) := by
    rw [place,List.map_cons,spell_cons,hx]
    rfl
  rw [reading,h3,price_cons,mul_sub]
  congr 1
  rw [← List.sum_map_mul_left,place,List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply,ratio,pull,place]
  ring

theorem small_list {E : Type*} (l : List E) {f : E → ℝ × ℕ → ℝ}
    (h : ∀ a ∈ l, Tendsto (f a) near (𝓝 0)) :
    Tendsto (fun q => (l.map fun a => f a q).sum) near (𝓝 0) := by
  have := tendsto_list_sum l h
  simpa using this

theorem tame_list {E : Type*} (l : List E) {f : E → ℝ × ℕ → ℝ} (h : ∀ a ∈ l, Tame (f a)) :
    Tame fun q => (l.map fun a => f a q).sum := by
  induction l with
  | nil => exact Tame.of_small tendsto_const_nhds
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem exists_perm (h : y ∈ T) : ∃ T', T.Perm (y :: T') := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem h
  exact ⟨A ++ B,List.perm_middle⟩

/-- Weighted readings are bounded. -/
theorem reading_tame (he : Expansion i j ν) (hn : Null i j ν) (hc : Constant i j ν)
    (hp : Positive i j ν) (hb : Bounded i j ν) (h : Good L T) : Tame (reading i j ν L T) := by
  suffices key : ∀ n (T : List Cell), (T.filter fun x => x.rank ≠ 0).length ≤ n → Good L T →
      Tame (reading i j ν L T) from key _ T le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT h
    by_cases h0 : ∀ x ∈ T, x.rank = 0
    · obtain ⟨δ,hδ⟩ := h.fit.exists
      have h1 : place T δ = place T 0 := List.map_congr_left fun x hx => by
        rw [point_zero (h0 x hx),point_zero (h0 x hx)]
      have h2 := h1 ▸ Fit.placed h hδ
      have h3 : 0 < δ / 128 := div_pos hδ.1 (by norm_num)
      refine Tame.of_sub (reading_base hn h0 h3 (by linarith) h2) ?_
      obtain ⟨M,hM⟩ := hb.read (h2.clear h3 (by linarith))
      refine IsBigO.of_bound M ((near_snd.eventually hM).mono fun q hq => ?_)
      rwa [norm_one,mul_one]
    · push Not at h0
      obtain ⟨x,hx,hr⟩ := h0
      obtain ⟨T₀,hT₀⟩ := exists_perm hx
      have h1 := h.perm hT₀
      rw [reading_perm hT₀]
      obtain ⟨s,hs⟩ := h1.single x List.mem_cons_self hr
      have hl := (hT₀.filter fun x => decide (x.rank ≠ 0)).length_eq
      rw [List.filter_cons_of_pos (by simpa using hr),List.length_cons] at hl
      refine Tame.of_sub (reading_expand he h1 hs) (tame_list _ fun y hy => ?_)
      have hrr : x.rank ≠ y.rank := fun h2 => hr ((List.pairwise_cons.mp h1.apart).1 y hy h2).1
      refine (ratio_tame hr hrr).mul ?_
      obtain ⟨T',hT'⟩ := exists_perm hy
      have h2 := h1.tail.perm hT'
      rw [pull_perm hT']
      refine Tame.of_sub (pull_limit hn hc h2 s) ((cost_tame y).mul ((factor_tame hp s _).mul ?_))
      refine ih (n - 1) (by omega) _ ?_ (h2.rest s)
      have h3 := (hT'.filter fun x => decide (x.rank ≠ 0)).length_eq
      have h4 : ((y.rest s ++ T').filter fun x => decide (x.rank ≠ 0)).length ≤
          ((y :: T').filter fun x => decide (x.rank ≠ 0)).length := by
        obtain ⟨c,m,κ⟩ := y
        rw [List.filter_append,List.length_append,← List.singleton_append,List.filter_append,
          List.length_append]
        gcongr
        by_cases hm : m = 0 <;> cases κ <;> simp [Cell.rest,Kind.rest,hm]
      omega

/-- A contraction which is not at the own base point is small. -/
theorem pull_small (he : Expansion i j ν) (hn : Null i j ν) (hc : Constant i j ν)
    (hp : Positive i j ν) (hb : Bounded i j ν) (h : Good L (x :: T)) (hx : x.rank ≠ 0)
    (hy : y ∈ T) (h0 : y.rank = 0 → y.base ≠ x.base) :
    Tendsto (fun q => ratio x y q.1 * pull i j ν L s y T q) near (𝓝 0) := by
  have hrr : x.rank ≠ y.rank := fun h2 => hx ((List.pairwise_cons.mp h.apart).1 y hy h2).1
  obtain ⟨T',hT'⟩ := exists_perm hy
  have h2 := h.tail.perm hT'
  have h3 := pull_limit hn hc h2 s
  have h4 := (factor_tame hp s y.kind).mul (reading_tame he hn hc hp hb (h2.rest s))
  rw [pull_perm hT']
  by_cases hb : x.base = y.base
  · refine mul_small (ratio_tame hx hrr) ?_
    have h5 := h3.add (small_mul (cost_small fun h6 => h0 h6 hb.symm) h4)
    simpa only [sub_add_cancel,add_zero] using h5
  · exact small_mul (ratio_far hx hb) (Tame.of_sub h3 ((cost_tame y).mul h4))

/-- A label close to a base point is taken there. -/
theorem absorb (he : Expansion i j ν) (hn : Null i j ν) (hc : Constant i j ν)
    (hp : Positive i j ν) (hb : Bounded i j ν) (h : Good L (x :: y :: T)) (hx : x.rank ≠ 0)
    (hs : x.kind = .single s) (hy : y.rank = 0) (hxy : x.base = y.base) :
    Tendsto (fun q => reading i j ν L (x :: y :: T) q -
      y.kind.factor (coefficient i j ν q.2) s * reading i j ν L (y.rest s ++ T) q) near (𝓝 0) := by
  have h1 := reading_expand he h hs
  have h2 := small_list T (f := fun z q => ratio x z q.1 * pull i j ν L s z (y :: T) q)
    fun z hz => pull_small he hn hc hp hb h hx (List.mem_cons_of_mem _ hz) fun h3 h4 =>
      ((List.pairwise_cons.mp h.tail.apart).1 z hz (hy.trans h3.symm)).2 (hxy.symm.trans h4.symm)
  have h3 := pull_limit hn hc h.tail s
  refine ((h1.add h2).add h3 |>.congr' ?_).trans (by simp)
  filter_upwards [near_fst.eventually self_mem_nhdsWithin] with q hq
  have h4 : ratio x y q.1 = 1 := by
    rw [ratio_near hx (hy ▸ hx) hxy hq,hy,Nat.cast_zero,sub_zero,Nat.abs_cast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hx)
  have h5 : y.cost q.1 = 1 := ite_eq_left hy
  simp only [List.map_cons,List.sum_cons,h4,h5]
  ring

/-- A label without a base point is small. -/
theorem absorb_none (he : Expansion i j ν) (hn : Null i j ν) (hc : Constant i j ν)
    (hp : Positive i j ν) (hb : Bounded i j ν) (h : Good L (x :: T)) (hx : x.rank ≠ 0)
    (h0 : ∀ y ∈ T, y.rank = 0 → y.base ≠ x.base) :
    Tendsto (reading i j ν L (x :: T)) near (𝓝 0) := by
  obtain ⟨s,hs⟩ := h.single x List.mem_cons_self hx
  have h1 := (reading_expand he h hs).add (small_list T
    (f := fun z q => ratio x z q.1 * pull i j ν L s z T q)
    fun z hz => pull_small he hn hc hp hb h hx hz (h0 z hz))
  simpa only [sub_add_cancel,add_zero] using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
