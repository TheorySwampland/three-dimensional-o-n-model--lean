module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Load

/-! The loaded tables satisfy the input of the recursion of leg weights, with the smoothed
amplitude at the auxiliary distance as the cost of an assisted double label,
offdiagonal/window.md, 把窗当作单腿. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two windowed_unit)
open Duration.Power (windowed_flip)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}
  {I O : Type} {c L C K : ℝ} {x : I → Site} {f : O → Window} {d r : I → ℕ} {w : O → ℝ}
  {P₀ M₀ : Finset O}

theorem two_unit (p : Profile i j ν) (a b : Site) :
    two i j ν (unit a) (unit b) = charge i j 1 ν (b - a) := by
  rw [← p.one]
  exact windowed_unit i j ν {a} {b}

theorem two_flip (f g : Window) : two i j ν f g = two i j ν g f := windowed_flip _ _

theorem triple_unit (a b c : Site) :
    windowed i j ν {unit a,unit a} {unit b,unit c} = triple i j ν a b c :=
  windowed_unit i j ν {a,a} {b,c}

theorem fit_zero (P M : Multiset (Growth.Leg I O)) (hP : loose P = 0) (hM : loose M = 0) :
    Fit P₀ M₀ P M := .inl ⟨by rw [hP]; exact Multiset.zero_le _,by rw [hM]; exact Multiset.zero_le _⟩

variable [DecidableEq I] [DecidableEq O]

/-- Two equal positive labels are taken out of an admissible table together. -/
theorem loaded_pair (h : BoundaryState β ν) (hij : i ≠ j) (hf : ∀ o, 0 ≤ f o ∧ f o ≠ 0)
    (n : ℕ) (k : I) (P M : Multiset (Growth.Leg I O))
    (hc : (.fix k::ₘ.fix k::ₘP+M).card ≤ n) :
    loaded i j ν P₀ M₀ x f r (.fix k::ₘ.fix k::ₘP) M ≤
      (16 * (2 ^ (n - 3) * n) ^ 4) * (M.map fun y => ((M.erase y).map fun v =>
        loaded i j ν P₀ M₀ x f r {.fix k,.fix k} {y,v} *
          loaded i j ν P₀ M₀ x f r P ((M.erase y).erase v)).sum).sum := by
  have nn := loaded_nonneg (P₀ := P₀) (M₀ := M₀) (x := x) (r := r) h hij fun o => (hf o).1
  by_cases hF : Fit P₀ M₀ (.fix k::ₘ.fix k::ₘP) M
  swap
  · rw [loaded,ite_eq_right hF]
    refine mul_nonneg (by positivity) (Multiset.sum_nonneg fun t ht => ?_)
    obtain ⟨y,-,rfl⟩ := Multiset.mem_map.mp ht
    refine Multiset.sum_nonneg fun t ht => ?_
    obtain ⟨v,-,rfl⟩ := Multiset.mem_map.mp ht
    exact mul_nonneg (nn _ _) (nn _ _)
  have hm := windowed_pair (load x f r) h hij (load_nonneg fun o => (hf o).1) (fun a => by
      cases a with
      | fix k => exact unit_ne_zero _
      | aux k => exact unit_ne_zero _
      | free o => exact (hf o).2) n P M (.fix k) (by
        simp only [Multiset.card_add,Multiset.card_cons] at hc; omega)
  rw [loaded,ite_eq_left hF]
  refine hm.trans_eq (congrArg (_ * ·) (congrArg _ (Multiset.map_congr rfl fun y hy => ?_)))
  refine congrArg _ (Multiset.map_congr rfl fun v hv => ?_)
  have hyv : ({y,v} : Multiset (Growth.Leg I O)) ≤ M := by
    obtain ⟨A,hA⟩ := Multiset.exists_cons_of_mem hy
    rw [hA,Multiset.erase_cons_head] at hv
    obtain ⟨B,hB⟩ := Multiset.exists_cons_of_mem hv
    rw [hA,hB]
    exact (Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr (Multiset.zero_le _))
  rw [loaded,loaded,ite_eq_left (hF.mono (by
      rw [loose_zero (P := {.fix k,.fix k}) (by simp)]; exact Multiset.zero_le _) (loose_mono hyv)),
    ite_eq_left (hF.mono (loose_mono ((Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)))
      (loose_mono ((Multiset.erase_le _ _).trans (Multiset.erase_le _ _))))]

section Input

variable (l : Loaded i j ν ρ c L C K x f d r w P₀ M₀) (p : Profile i j ν)
include l

omit [DecidableEq I] [DecidableEq O] in
/-- The double centres alone. -/
theorem Loaded.placed : Placed i j ν ρ c L C x (Empty.elim : Empty → Site) d r Empty.elim :=
  ⟨l.choice,l.between,fun _ o => o.elim,fun o => o.elim,fun o => o.elim,fun o => o.elim⟩

omit [DecidableEq I] [DecidableEq O] in
/-- A window against a leg of a double centre. -/
theorem Loaded.reach (o : O) {a : Growth.Leg I O} {k : I} (ha : a = .fix k ∨ a = .aux k) :
    two i j ν (load x f r a) (f o) ≤ √(axial i j ν (d k / 4)) * w o := by
  rcases ha with rfl | rfl
  exacts [(l.inner o k).1,(l.inner o k).2]

include p

omit [DecidableEq I] [DecidableEq O] in
/-- Two legs at different centres. -/
theorem Loaded.cross_leg {a b : Growth.Leg I O} (hab : centre a ≠ centre b) :
    loaded i j ν P₀ M₀ x f r {a} {b} ≤
      price (fun k => √(axial i j ν (d k / 4))) w a *
        price (fun k => √(axial i j ν (d k / 4))) w b := by
  have hD (k) : 0 ≤ √(axial i j ν (d k / 4)) := Real.sqrt_nonneg _
  have hpr (a : Growth.Leg I O) : 0 ≤ price (fun k => √(axial i j ν (d k / 4))) w a := by
    cases a <;> first | exact hD _ | exact l.weight _
  rw [loaded]
  split_ifs with hF
  swap
  · exact mul_nonneg (hpr _) (hpr _)
  change two i j ν (load x f r a) (load x f r b) ≤ _
  have bound {a' b' : Growth.Leg I Empty} (h : centre a' ≠ centre b') (u v : Site)
      (hu : place x Empty.elim r a' = u) (hv : place x Empty.elim r b' = v) :
      two i j ν (unit u) (unit v) ≤ price (fun k => √(axial i j ν (d k / 4))) Empty.elim a' *
        price (fun k => √(axial i j ν (d k / 4))) Empty.elim b' := by
    rw [two_unit p,← hu,← hv]
    exact (p.axis_le _).trans (l.placed.cross_leg p h)
  cases a with
  | fix k =>
    cases b with
    | fix k' =>
      exact bound (a' := .fix k) (b' := .fix k')
        (fun e => hab (congrArg Sum.inl (Sum.inl_injective e))) _ _ rfl rfl
    | aux k' =>
      exact bound (a' := .fix k) (b' := .aux k')
        (fun e => hab (congrArg Sum.inl (Sum.inl_injective e))) _ _ rfl rfl
    | free o => exact l.reach o (.inl rfl)
  | aux k =>
    cases b with
    | fix k' =>
      exact bound (a' := .aux k) (b' := .fix k')
        (fun e => hab (congrArg Sum.inl (Sum.inl_injective e))) _ _ rfl rfl
    | aux k' =>
      exact bound (a' := .aux k) (b' := .aux k')
        (fun e => hab (congrArg Sum.inl (Sum.inl_injective e))) _ _ rfl rfl
    | free o => exact l.reach o (.inr rfl)
  | free o =>
    cases b with
    | fix k => rw [two_flip,mul_comm]; exact l.reach o (.inl rfl)
    | aux k => rw [two_flip,mul_comm]; exact l.reach o (.inr rfl)
    | free o' =>
      rcases hF with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [loose_free,Multiset.singleton_le] at h₁ h₂
      · exact l.outer o h₁ o' h₂
      · change two i j ν (f o) (f o') ≤ w o * w o'
        rw [two_flip,mul_comm]
        exact l.outer o' h₂ o h₁

omit p [DecidableEq O] in
/-- One double label against a window and another leg. -/
theorem Loaded.mixed_leg (k : I) (o : O) {a : Growth.Leg I O} (ha : a ≠ .fix k)
    (hb : ∀ o, a ≠ .free o) :
    windowed i j ν {unit (x k),unit (x k)} {load x f r a,f o} ≤
      K * (envelope i j ν ρ (r k) *
        (near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) w k a * w o)) := by
  cases a with
  | fix k' => exact (l.mixed k o k' fun e => ha (by rw [e])).1
  | aux k' =>
    simp only [near]
    split_ifs with e
    · subst e; exact l.own k' o
    · exact (l.mixed k o k' e).2
  | free o' => exact (hb o' rfl).elim

end Input

/-- The recursion applies to every loaded table. The constant does not depend on the
mass of the auxiliary dipoles or on the weights of the windows. -/
theorem loaded_weighted (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) (c K : ℝ) :
    ∃ K' : ℝ, ∀ {I O : Type} [DecidableEq I] [DecidableEq O] {L C : ℝ} {x : I → Site} {f : O → Window} {d r : I → ℕ}
      {w : O → ℝ} {P₀ M₀ : Finset O}, Loaded i j ν ρ c L C K x f d r w P₀ M₀ →
      Weighted (loaded i j ν P₀ M₀ x f r) (fun k => axial i j ν (r k))
        (fun k => √(axial i j ν (d k / 4))) (fun k => envelope i j ν ρ (r k)) w n K' L := by
  have p := profile h hij
  have q := reflected_estimate h hij
  obtain ⟨K₃,h₃⟩ := q.chain c
  obtain ⟨K₄,h₄⟩ := q.mirror c
  let S : ℝ := (128:ℝ) ^ ρ
  have hS : 0 < S := by positivity
  let K₁ : ℝ := n * 4 ^ (n - 2)
  let K₂ : ℝ := 16 * (2 ^ (n - 3) * n) ^ 4
  have h₁ : 0 ≤ K₁ := by positivity
  have h₂ : 0 ≤ K₂ := by positivity
  let K' := K₁ + K₂ + |K₃| * S + |K₄| * S ^ 2 + |K|
  have a₃ : 0 ≤ |K₃| * S := by positivity
  have a₄ : 0 ≤ |K₄| * S ^ 2 := by positivity
  have a₅ := abs_nonneg K
  have b₁ : K₁ ≤ K' := by unfold K'; linarith
  have b₂ : K₂ ≤ K' := by unfold K'; linarith
  have b₃ : |K₃| * S ≤ K' := by unfold K'; linarith
  have b₄ : |K₄| * S ^ 2 ≤ K' := by unfold K'; linarith
  have b₅ : |K| ≤ K' := by unfold K'; linarith
  have b₀ : 0 ≤ K' := h₁.trans b₁
  refine ⟨K',fun {I O _ _ L C x f d r w P₀ M₀} l => ?_⟩
  have hw (o) := l.window o
  have nn := loaded_nonneg (P₀ := P₀) (M₀ := M₀) (x := x) (r := r) h hij fun o => (hw o).1
  have low (k : I) : 64 ≤ r k := (l.choice k).low
  have hE (k : I) : 0 < envelope i j ν ρ (r k) := p.envelope_pos (by have := low k; omega)
  have hdouble (k : I) : double i j ν (r k / 64) ≤ S * envelope i j ν ρ (r k) := by
    have := low k
    have hz : (0:ℝ) < (r k / 64 : ℕ) := by exact_mod_cast (by omega : 0 < r k / 64)
    refine (double_le_scale (ρ := ρ) (by omega) (Nat.div_le_self _ _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hρ) (hE k).le)
    rw [div_le_iff₀ hz]
    exact_mod_cast (by omega : r k ≤ 128 * (r k / 64))
  have ratio (k : I) : axial i j ν (r k / 16) ≤ c * axial i j ν (r k) :=
    (p.anti (Nat.div_le_div_left (by norm_num) (by norm_num))).trans (l.choice k).ratio
  have near_nonneg (k : I) (a : Growth.Leg I O) :
      0 ≤ near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) w k a := by
    cases a with
    | fix k' => exact Real.sqrt_nonneg _
    | aux k' => simp only [near]; split_ifs <;> exact Real.sqrt_nonneg _
    | free o => exact l.weight o
  refine ⟨fun k => ⟨p.pos _,Real.sqrt_pos.mpr (p.pos _),(hE k).le⟩,l.weight,nn,
    fun P M => ?_,?_,fun P M hc => ?_,fun Γ E P M P' M' hc hs a ha => ?_,fun k P M hc => ?_,
    fun k => ?_,fun a b hab => l.cross_leg p hab,fun k => ?_,fun k a b ha hb => ?_,
    fun k k' hk => ?_⟩
  · by_cases hF : Fit P₀ M₀ P M
    · rw [loaded,loaded,ite_eq_left hF,ite_eq_left (Fit.swap.mp hF),windowed_flip]
    · rw [loaded,loaded,ite_eq_right hF,ite_eq_right (mt Fit.swap.mpr hF)]
  · rw [loaded,ite_eq_left (fit_zero _ _ rfl rfl)]
    exact (windowed_unit i j ν 0 0).trans p.empty
  · rw [loaded]
    split_ifs
    · exact Duration.windowed_unbalanced h hij (by simpa only [Multiset.card_map] using hc)
    · rfl
  · refine (loaded_exchange h hij hw n Γ E P M P' M' hc hs a ha).trans
      (mul_le_mul_of_nonneg_right b₁ (add_nonneg ?_ ?_)) <;>
    · refine Multiset.sum_nonneg fun t ht => ?_
      obtain ⟨y,-,rfl⟩ := Multiset.mem_map.mp ht
      exact mul_nonneg (nn _ _) (nn _ _)
  · refine (loaded_pair h hij hw n k P M hc).trans
      (mul_le_mul_of_nonneg_right b₂ (Multiset.sum_nonneg fun t ht => ?_))
    obtain ⟨y,-,rfl⟩ := Multiset.mem_map.mp ht
    refine Multiset.sum_nonneg fun t ht => ?_
    obtain ⟨v,-,rfl⟩ := Multiset.mem_map.mp ht
    exact mul_nonneg (nn _ _) (nn _ _)
  · rw [loaded,ite_eq_left (fit_zero _ _ rfl rfl)]
    change two i j ν (unit (x k)) (unit (x k + axis (r k))) = _
    rw [two_unit p,add_sub_cancel_left,axial]
  · rw [Real.sq_sqrt (p.pos _).le]
    exact (l.choice k).mass
  · have hna := near_nonneg k a
    have hnb := near_nonneg k b
    rw [loaded]
    split_ifs with hF
    swap
    · have := (hE k).le
      positivity
    change windowed i j ν {unit (x k),unit (x k)} {load x f r a,load x f r b} ≤ _
    have bound {a' b' : Growth.Leg I Empty} (ha' : a' ≠ .fix k) (hb' : b' ≠ .fix k)
        (u v : Site) (hu : place x Empty.elim r a' = u) (hv : place x Empty.elim r b' = v) :
        windowed i j ν {unit (x k),unit (x k)} {unit u,unit v} ≤ K' * envelope i j ν ρ (r k) *
          near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) Empty.elim k a' *
          near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) Empty.elim k b' := by
      obtain ⟨ha₁,ha₂⟩ := l.placed.near_leg p k ha'
      obtain ⟨hb₁,hb₂⟩ := l.placed.near_leg p k hb'
      rw [hu] at ha₁ ha₂
      rw [hv] at hb₁ hb₂
      rw [triple_unit]
      refine (h₃ (r k) (low k) (ratio k) (x k) _ _ ha₁ hb₁).trans ?_
      rw [Real.sqrt_mul (p.pos _).le,mul_assoc (K' * _)]
      refine mul_le_mul ?_ (mul_le_mul ha₂ hb₂ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ha₂))
        (by positivity) (mul_nonneg b₀ (hE k).le)
      have hd := (p.double_pos (r k / 64)).le
      calc K₃ * double i j ν (r k / 64) ≤ |K₃| * (S * envelope i j ν ρ (r k)) :=
            mul_le_mul (le_abs_self _) (hdouble k) hd (abs_nonneg _)
        _ = |K₃| * S * envelope i j ν ρ (r k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right b₃ (hE k).le
    have mix (o : O) {a : Growth.Leg I O} (ha : a ≠ .fix k) (hb : ∀ o, a ≠ .free o)
        (hna : 0 ≤ near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) w k a) :
        windowed i j ν {unit (x k),unit (x k)} {load x f r a,f o} ≤ K' * envelope i j ν ρ (r k) *
          near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) w k a * w o := by
      have h₀ := l.weight o
      have h₁ := (hE k).le
      refine (l.mixed_leg k o ha hb).trans ?_
      calc _ ≤ K' * (envelope i j ν ρ (r k) * (near (fun k => axial i j ν (r k))
              (fun k => √(axial i j ν (d k / 4))) w k a * w o)) :=
            mul_le_mul_of_nonneg_right ((le_abs_self K).trans b₅) (by positivity)
        _ = _ := by ring
    cases a with
    | fix k₁ =>
      have h₁' : k₁ ≠ k := fun e => ha (by rw [e])
      cases b with
      | fix k₂ =>
        exact bound (a' := .fix k₁) (b' := .fix k₂) (by simpa using h₁')
          (by simpa using fun e : k₂ = k => hb (by rw [e])) _ _ rfl rfl
      | aux k₂ =>
        exact bound (a' := .fix k₁) (b' := .aux k₂) (by simpa using h₁') (by simp)
          _ _ rfl rfl
      | free o => exact mix o ha (by simp) hna
    | aux k₁ =>
      cases b with
      | fix k₂ =>
        exact bound (a' := .aux k₁) (b' := .fix k₂) (by simp)
          (by simpa using fun e : k₂ = k => hb (by rw [e])) _ _ rfl rfl
      | aux k₂ =>
        exact bound (a' := .aux k₁) (b' := .aux k₂) (by simp) (by simp) _ _ rfl rfl
          | free o => exact mix o ha (by simp) hna
    | free o =>
      have turn (g : Window) : ({f o,g} : Multiset Window) = {g,f o} := Multiset.pair_comm _ _
      change windowed i j ν _ {f o,load x f r b} ≤ _
      rw [turn]
      cases b with
      | fix k₂ =>
        refine (mix o (a := .fix k₂) hb (by simp) hnb).trans_eq ?_
        simp only [near]; ring
      | aux k₂ =>
        refine (mix o (a := .aux k₂) hb (by simp) hnb).trans_eq ?_
        change _ * near _ _ w k (.aux k₂) * w o = _ * w o * near _ _ w k (.aux k₂)
        ring
      | free o' =>
        have hl : loose ({.free o,.free o'} : Multiset (Growth.Leg I O)) = {o,o'} := rfl
        have hside : o ≠ o' ∧ ((o ∈ P₀ ∧ o' ∈ P₀) ∨ (o ∈ M₀ ∧ o' ∈ M₀)) := by
          have sub {T : Finset O} (hT : ({o,o'} : Multiset O) ≤ T.val) : o ≠ o' ∧ o ∈ T ∧ o' ∈ T := by
            have hn := Multiset.nodup_of_le hT T.nodup
            refine ⟨by simpa using hn,Multiset.mem_of_le hT (by simp),Multiset.mem_of_le hT (by simp)⟩
          rcases hF with ⟨-,h₂⟩ | ⟨-,h₂⟩ <;> rw [hl] at h₂ <;> obtain ⟨u₁,u₂,u₃⟩ := sub h₂
          · exact ⟨u₁,.inr ⟨u₂,u₃⟩⟩
          · exact ⟨u₁,.inl ⟨u₂,u₃⟩⟩
        change windowed i j ν _ {f o',f o} ≤ _
        rw [Multiset.pair_comm (f o') (f o)]
        refine (l.both k o o' hside.1 hside.2).trans ?_
        have := l.weight o
        have := l.weight o'
        have := (hE k).le
        change K * (envelope i j ν ρ (r k) * (w o * w o')) ≤ K' * envelope i j ν ρ (r k) * w o * w o'
        calc _ ≤ K' * (envelope i j ν ρ (r k) * (w o * w o')) :=
              mul_le_mul_of_nonneg_right ((le_abs_self K).trans b₅) (by positivity)
          _ = _ := by ring
  · have hk₁ := (l.choice k).high
    have hk₂ := (l.choice k').high
    have h₅ := l.between k k' hk
    have h₆ := l.between k' k hk.symm
    rw [radius_comm] at h₆
    rw [loaded,ite_eq_left (fit_zero _ _ rfl rfl)]
    refine ((windowed_unit i j ν {x k,x k,x k' + axis (r k')} {x k + axis (r k),x k',x k'}).trans_le
      (h₄ (r k) (r k') (low k) (low k') (ratio k) (ratio k') (x k) (x k')
        (by omega) (by omega))).trans ?_
    have e₁ := (hE k).le
    have e₂ := (hE k').le
    have d₁ := (p.double_pos (r k / 64)).le
    have d₂ := (p.double_pos (r k' / 64)).le
    have hdd := mul_le_mul (hdouble k) (hdouble k') d₂ (by positivity)
    calc _ ≤ |K₄| * (S * envelope i j ν ρ (r k) * (S * envelope i j ν ρ (r k')) *
            √(axial i j ν (r k) * axial i j ν (r k'))) :=
          mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right hdd (Real.sqrt_nonneg _))
            (by positivity) (abs_nonneg _)
      _ = |K₄| * S ^ 2 * (envelope i j ν ρ (r k) * envelope i j ν ρ (r k') *
            √(axial i j ν (r k) * axial i j ν (r k'))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b₄ (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
