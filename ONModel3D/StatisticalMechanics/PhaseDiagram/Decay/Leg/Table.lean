module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Weight

/-! Bounds of tables of double labels and windows by one factor for every label,
offdiagonal/window.md (1) in the form used by all three applications: the windows are
read against the sites of a zone by a common ordinary weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two windowed_unit)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The windows `f` read against the sites of `Z`. The weight `G` is below the ordinary
weight of every double label, and `b` is below its smoothed amplitude. -/
structure Reading (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ K G b : ℝ)
    (Z : Set Site) {O : Type} (f : O → Window) (w : O → ℝ) (P₀ M₀ : Finset O) : Prop where
  window : ∀ o, 0 ≤ f o ∧ f o ≠ 0
  weight : ∀ o, 0 ≤ w o
  base : 0 ≤ G ∧ G ≤ 1
  low : 0 ≤ b
  inner : ∀ o, ∀ z ∈ Z, two i j ν (unit z) (f o) ≤ G * w o
  outer : ∀ o ∈ P₀, ∀ o' ∈ M₀, two i j ν (f o) (f o') ≤ w o * w o'
  mixed : ∀ o, ∀ x ∈ Z, ∀ z ∈ Z, z ≠ x → windowed i j ν {unit x,unit x} {unit z,f o} ≤
    K * (envelope i j ν ρ (radius (z - x)) *
      (max G √(axial i j ν (radius (z - x))) * w o))
  both : ∀ x ∈ Z, ∀ o o', o ≠ o' → ((o ∈ P₀ ∧ o' ∈ P₀) ∨ (o ∈ M₀ ∧ o' ∈ M₀)) →
    windowed i j ν {unit x,unit x} {f o,f o'} ≤ K * (b * (w o * w o'))

/-- The windows of the double labels in `X` and the ordinary windows in `P`. -/
def doubledWindow {I O : Type} (x : I → Site) (f : O → Window) (X : Finset I) (P : Finset O) :
    Multiset Window :=
  X.val.map (fun k => unit (x k)) + X.val.map (fun k => unit (x k)) + P.val.map f

theorem table_bound (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I O : Type} [DecidableEq I] [DecidableEq O] (x : I → Site) (d : I → ℕ) (f : O → Window) (w : O → ℝ)
      (G b : ℝ) (Z : Set Site) (X Y : Finset I) (P Q : Finset O),
      Reading i j ν ρ K G b Z f w P Q → (∀ k, 1 ≤ d k) → (∀ k s, s ≤ d k → x k + axis s ∈ Z) →
      (∀ k l, k ≠ l → d k ≤ max 1 (radius (x k - x l))) →
      (∀ k, G ≤ √(axial i j ν (d k / 4))) → (∀ k, b ≤ envelope i j ν ρ (d k)) →
      Disjoint X Y → Disjoint P Q → X.card + Y.card + P.card + Q.card ≤ n →
        windowed i j ν (doubledWindow x f X P) (doubledWindow x f Y Q) ≤
          C * (∏ k ∈ X ∪ Y, envelope i j ν ρ (d k)) * ∏ o ∈ P ∪ Q, w o := by
  have p := profile h hij
  have q := reflected_estimate h hij
  obtain ⟨c,-,hs⟩ := select p q hρ (le_refl (2 * ρ))
  obtain ⟨K₃,h₃⟩ := q.chain c
  let S : ℝ := (128:ℝ) ^ ρ
  have hS : 0 < S := by positivity
  let K₀ := |K| + |K₃| * S
  have hK₀ : |K| ≤ K₀ := le_add_of_nonneg_right (by positivity)
  have hK₀' : |K₃| * S ≤ K₀ := le_add_of_nonneg_left (abs_nonneg K)
  have hK₀₀ : 0 ≤ K₀ := (abs_nonneg K).trans hK₀
  obtain ⟨m,hm⟩ := leg_weight.{0,0} (2 * n)
  obtain ⟨K',hK'⟩ := loaded_weighted h hij hρ m c K₀
  obtain ⟨L,A,-,hA,hL⟩ := hm K'
  obtain ⟨M,B,hM,-,hB,hs⟩ := hs (max L 1) 0
  let t := 64 * M
  have ht : 1 < t := by unfold t; omega
  let s := fun d => if h : t ≤ d then (hs d h).choose else 0
  have hsp (d : ℕ) (h : t ≤ d) : Choice i j ν ρ c (max L 1) B d (s d) := by
    simp only [s,h,dite_true]
    exact (hs d h).choose_spec.1
  have hb := p.double_pos 1
  let T := max 1 (max B ((t:ℝ) ^ ρ / double i j ν 1))
  have hT₁ : 1 ≤ T := le_max_left _ _
  refine ⟨A * T ^ n,by positivity,?_⟩
  intro I O _ _ x d f w G b Z X Y P Q rd hd hZ hxx hG hbE hX hP hn
  let J := {k // t ≤ d k}
  let U := {k // ¬ t ≤ d k}
  let φ : O ⊕ (U ⊕ U) → Window := Sum.elim f (Sum.elim (fun k => unit (x k.val)) fun k => unit (x k.val))
  let ω : O ⊕ (U ⊕ U) → ℝ := Sum.elim w fun _ => 1
  let sh := fun X : Finset I => X.subtype fun k => ¬ t ≤ d k
  let P' := P.disjSum ((sh X).disjSum (sh X))
  let Q' := Q.disjSum ((sh Y).disjSum (sh Y))
  have he (X : Finset I) (P : Finset O) : doubledWindow x f X P =
      doubledWindow (fun k : J => x k.val) φ (X.subtype fun k => t ≤ d k)
        (P.disjSum ((sh X).disjSum (sh X))) := by
    simp only [doubledWindow,φ,Finset.disjSum,Multiset.disjSum,Multiset.map_add,Multiset.map_map,
      Function.comp_def,Sum.elim_inl,Sum.elim_inr,sh]
    rw [split_map (fun k => unit (x k)) X fun k => t ≤ d k]
    abel
  have g₁ (r : ℕ) : axial i j ν r ≤ 1 := p.le_one r
  have hroot (r : ℕ) : √(axial i j ν r) ≤ 1 := Real.sqrt_le_one.mpr (g₁ r)
  have hself (r : ℕ) : axial i j ν r ≤ √(axial i j ν r) := by
    apply Real.le_sqrt_of_sq_le
    exact pow_le_of_le_one (p.pos r).le (g₁ r) two_ne_zero
  have mem (k : I) : x k ∈ Z := by simpa [axis] using hZ k 0 (Nat.zero_le _)
  have hr (k : J) := hsp _ k.property
  have low (k : J) : 64 ≤ s (d k.val) := (hr k).low
  have high (k : J) : 256 * s (d k.val) ≤ d k.val := (hr k).high
  have memr (k : J) : x k.val + axis (s (d k.val)) ∈ Z := hZ _ _ (by have := high k; omega)
  have hE (k : J) : 0 < envelope i j ν ρ (s (d k.val)) :=
    p.envelope_pos (by have := low k; omega)
  have envelope_le_aux (k : J) {e : ℕ} (he : s (d k.val) ≤ e) :
      envelope i j ν ρ e ≤ envelope i j ν ρ (s (d k.val)) :=
    p.envelope_anti hρ (by have := low k; omega) he
  have dist (k : J) (l : I) (hl : k.val ≠ l) : d k.val ≤ radius (x l - x k.val) := by
    have := hxx k.val l hl
    have := k.property
    rw [radius_comm]
    omega
  have dista (k l : J) (hl : k ≠ l) :
      d k.val ≤ 2 * radius (x l.val + axis (s (d l.val)) - x k.val) ∧
      d l.val ≤ 2 * radius (x l.val + axis (s (d l.val)) - x k.val) := by
    have h₁ := dist k l.val fun e => hl (Subtype.ext e)
    have h₂ := dist l k.val fun e => hl (Subtype.ext e.symm)
    rw [radius_comm] at h₂
    have h₃ := radius_shift' (x l.val) (x k.val) (s (d l.val))
    have := high l
    omega
  -- the reflected chain at a long centre
  have chain (k : J) {y z : Site} (hy : s (d k.val) ≤ radius (y - x k.val))
      (hz : s (d k.val) ≤ radius (z - x k.val)) {a b : ℝ}
      (ha : √(axial i j ν (radius (y - x k.val))) ≤ a)
      (hb : √(axial i j ν (radius (z - x k.val))) ≤ b) :
      windowed i j ν {unit (x k.val),unit (x k.val)} {unit y,unit z} ≤
        K₀ * (envelope i j ν ρ (s (d k.val)) * (a * b)) := by
    have hl := low k
    rw [triple_unit]
    refine (h₃ _ hl ((p.anti (Nat.div_le_div_left (by norm_num) (by norm_num))).trans (hr k).ratio)
      _ _ _ hy hz).trans ?_
    have hz : (0:ℝ) < (s (d k.val) / 64 : ℕ) := by exact_mod_cast (by omega : 0 < s (d k.val) / 64)
    have hdb : double i j ν (s (d k.val) / 64) ≤ S * envelope i j ν ρ (s (d k.val)) := by
      refine (double_le_scale (ρ := ρ) (by omega) (Nat.div_le_self _ _)).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hρ) (hE k).le)
      rw [div_le_iff₀ hz]
      exact_mod_cast (by omega : s (d k.val) ≤ 128 * (s (d k.val) / 64))
    have hd₀ := (p.double_pos (s (d k.val) / 64)).le
    have ha₀ := (Real.sqrt_nonneg _).trans ha
    have hE₀ := (hE k).le
    rw [Real.sqrt_mul (p.pos _).le]
    calc _ ≤ |K₃| * (S * envelope i j ν ρ (s (d k.val))) * (a * b) :=
          mul_le_mul (mul_le_mul (le_abs_self _) hdb hd₀ (abs_nonneg _))
            (mul_le_mul ha hb (Real.sqrt_nonneg _) ha₀) (by positivity) (by positivity)
      _ = |K₃| * S * (envelope i j ν ρ (s (d k.val)) * (a * b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK₀' (mul_nonneg hE₀
          (mul_nonneg ha₀ ((Real.sqrt_nonneg _).trans hb)))
  -- a window at a long centre
  have read (k : J) (o : O) {z : Site} (hz : z ∈ Z) (hzk : s (d k.val) ≤ radius (z - x k.val))
      {a : ℝ} (ha₁ : G ≤ a) (ha₂ : √(axial i j ν (radius (z - x k.val))) ≤ a) : windowed i j ν {unit (x k.val),unit (x k.val)} {unit z,f o} ≤
        K₀ * (envelope i j ν ρ (s (d k.val)) * (a * w o)) := by
    have hw := rd.weight o
    have ha := max_le ha₁ ha₂
    have hG₀ : 0 ≤ max G √(axial i j ν (radius (z - x k.val))) := rd.base.1.trans (le_max_left _ _)
    have hE₀ := (hE k).le
    have hne : z ≠ x k.val := by
      rintro rfl
      have := low k
      rw [sub_self,radius_zero] at hzk
      omega
    refine (rd.mixed o _ (mem k.val) z hz hne).trans ?_
    have h₁ := envelope_le_aux k hzk
    have h₂ : 0 ≤ envelope i j ν ρ (radius (z - x k.val)) :=
      (p.envelope_pos (by have := low k; omega)).le
    exact mul_le_mul ((le_abs_self K).trans hK₀) (by gcongr) (by positivity) hK₀₀
  have unitnn (z : Site) : 0 ≤ unit z ∧ unit z ≠ 0 := ⟨unit_nonneg z,unit_ne_zero z⟩
  have near (k : J) (l : U) : s (d k.val) ≤ radius (x l.val - x k.val) ∧
      √(axial i j ν (radius (x l.val - x k.val))) ≤ 1 := by
    have := dist k l.val fun e => l.property (e ▸ k.property)
    have := high k
    exact ⟨by omega,hroot _⟩
  have loadedJ : Loaded i j ν ρ c (max L 1) B K₀ (fun k : J => x k.val) φ (fun k => d k.val)
      (fun k => s (d k.val)) ω P' Q' := by
    refine ⟨hr,fun k l hkl => ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have := dist k l.val fun e => hkl (Subtype.ext e)
      rwa [radius_comm] at this
    · rintro (o | o | o)
      exacts [rd.window o,unitnn _,unitnn _]
    · rintro (o | o)
      exacts [rd.weight o,zero_le_one]
    · have un (k : J) (l : U) : two i j ν (unit (x k.val)) (unit (x l.val)) ≤
            √(axial i j ν (d k.val / 4)) * 1 ∧
          two i j ν (unit (x k.val + axis (s (d k.val)))) (unit (x l.val)) ≤
            √(axial i j ν (d k.val / 4)) * 1 := by
        have h₁ := dist k l.val fun e => l.property (e ▸ k.property)
        have h₂ := radius_shift (x l.val) (x k.val) (s (d k.val))
        have h₃ := high k
        rw [two_unit p,two_unit p,mul_one]
        exact ⟨((p.axis_le _).trans (hself _)).trans (Real.sqrt_le_sqrt (p.anti (by omega))),
          ((p.axis_le _).trans (hself _)).trans (Real.sqrt_le_sqrt (p.anti (by omega)))⟩
      rintro (o | o | o) k
      · have hw := mul_le_mul_of_nonneg_right (hG k.val) (rd.weight o)
        exact ⟨(rd.inner o _ (mem _)).trans hw,(rd.inner o _ (memr k)).trans hw⟩
      · exact un k o
      · exact un k o
    · have uu (l l' : U) : two i j ν (unit (x l.val)) (unit (x l'.val)) ≤ 1 * 1 := by
        rw [two_unit p,one_mul]; exact (p.axis_le _).trans (g₁ _)
      have uw (l : U) (o : O) : two i j ν (unit (x l.val)) (f o) ≤ w o :=
        (rd.inner o _ (mem _)).trans (mul_le_of_le_one_left (rd.weight o) rd.base.2)
      rintro (o | o) ho (o' | o') ho'
      · exact rd.outer o (Finset.inl_mem_disjSum.mp ho) o' (Finset.inl_mem_disjSum.mp ho')
      · rw [show ω (.inr o') = 1 from rfl,mul_one,two_flip]
        rcases o' with l | l <;> exact uw l o
      · rw [show ω (.inr o) = 1 from rfl,one_mul]
        rcases o with l | l <;> exact uw l o'
      · rcases o with l | l <;> rcases o' with l' | l' <;> exact uu l l'
    · have hown (k : J) : radius (x k.val + axis (s (d k.val)) - x k.val) = s (d k.val) := by
        rw [add_sub_cancel_left,radius_axis]
      have un (k : J) (l : U) := chain k (y := x k.val + axis (s (d k.val))) (z := x l.val)
        (hown k).ge (near k l).1 (by rw [hown k]) (near k l).2
      rintro k (o | o | o)
      · refine read k o (memr k) (hown k).ge ((hG k.val).trans (Real.sqrt_le_sqrt (p.anti ?_)))
          (by rw [hown k])
        have := high k
        omega
      · exact un k o
      · exact un k o
    · have un (k l : J) (hl : l ≠ k) (u : U) := And.intro
        (chain k (y := x l.val) (z := x u.val) (a := √(axial i j ν (d l.val / 4)))
          (by have := dist k l.val fun e => hl (Subtype.ext e.symm); have := high k; omega)
          (near k u).1 (Real.sqrt_le_sqrt (p.anti (by
            have := dist l k.val fun e => hl (Subtype.ext e)
            rw [radius_comm] at this; omega))) (near k u).2)
        (chain k (y := x l.val + axis (s (d l.val))) (z := x u.val)
          (a := √(axial i j ν (d l.val / 4)))
          (by have := dista k l hl.symm; have := high k; omega)
          (near k u).1 (Real.sqrt_le_sqrt (p.anti (by have := dista k l hl.symm; omega)))
          (near k u).2)
      rintro k (o | o | o) l hl
      · exact ⟨read k o (mem _) (by
            have := dist k l.val fun e => hl (Subtype.ext e.symm); have := high k; omega) (hG _)
            (Real.sqrt_le_sqrt (p.anti (by
              have := dist l k.val fun e => hl (Subtype.ext e)
              rw [radius_comm] at this; omega))),
          read k o (memr l) (by have := dista k l hl.symm; have := high k; omega) (hG _)
            (Real.sqrt_le_sqrt (p.anti (by have := dista k l hl.symm; omega)))⟩
      · exact un k l hl o
      · exact un k l hl o
    · have uu (k : J) (l l' : U) := chain k (near k l).1 (near k l').1 (near k l).2 (near k l').2
      have uw (k : J) (l : U) (o : O) : windowed i j ν {unit (x k.val),unit (x k.val)}
          {unit (x l.val),f o} ≤ K₀ * (envelope i j ν ρ (s (d k.val)) * (1 * w o)) :=
        read k o (mem _) (near k l).1 rd.base.2 (near k l).2
      have wu (k : J) (l : U) (o : O) : windowed i j ν {unit (x k.val),unit (x k.val)}
          {f o,unit (x l.val)} ≤ K₀ * (envelope i j ν ρ (s (d k.val)) * (w o * 1)) := by
        rw [Multiset.pair_comm (f o),mul_comm (w o)]; exact uw k l o
      rintro k (o | o) (o' | o') hne hside
      · have hside' : (o ∈ P ∧ o' ∈ P) ∨ (o ∈ Q ∧ o' ∈ Q) := by
          simpa only [P',Q',Finset.inl_mem_disjSum] using hside
        refine (rd.both _ (mem k.val) o o' (fun e => hne (by rw [e])) hside').trans ?_
        have h₁ := rd.weight o
        have h₂ := rd.weight o'
        have h₃ := (hbE k.val).trans (envelope_le_aux k (by have := high k; omega))
        have h₄ := (hE k).le
        calc K * (b * (w o * w o')) ≤ |K| * (envelope i j ν ρ (s (d k.val)) * (w o * w o')) := by
              have := rd.low
              exact mul_le_mul (le_abs_self K) (by gcongr) (by positivity) (abs_nonneg K)
          _ ≤ _ := mul_le_mul_of_nonneg_right hK₀ (by positivity)
      · rcases o' with l | l <;> exact wu k l o
      · rcases o with l | l <;> exact uw k l o'
      · rcases o with l | l <;> rcases o' with l' | l' <;> exact uu k l l'
  have dX : Disjoint (X.subtype fun k => t ≤ d k) (Y.subtype fun k => t ≤ d k) :=
    Finset.disjoint_left.mpr fun k hk hk' => Finset.disjoint_left.mp hX
      (Finset.mem_subtype.mp hk) (Finset.mem_subtype.mp hk')
  have dP : Disjoint P' Q' := by
    refine Finset.disjoint_left.mpr ?_
    rintro (o | o | o) hk hk' <;> simp only [P',Q',Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,
      sh,Finset.mem_subtype] at hk hk'
    · exact Finset.disjoint_left.mp hP hk hk'
    all_goals exact Finset.disjoint_left.mp hX hk hk'
  have hc (X : Finset I) : (X.subtype fun k => t ≤ d k).card + (sh X).card = X.card := by
    have := congrArg Multiset.card (split_map x X fun k => t ≤ d k)
    simpa only [Multiset.card_add,Multiset.card_map,Finset.card_val] using this.symm
  let e := fun d => envelope i j ν ρ (s d) * √(axial i j ν (d / 4)) / √(axial i j ν (s d))
  have he₀ (k : J) : 0 ≤ e (d k.val) := by
    have := (hE k).le
    positivity
  have half (X : Finset I) : ∏ k ∈ X.subtype (fun k => t ≤ d k), e (d k) ≤
      T ^ X.card * ∏ k ∈ X, envelope i j ν ρ (d k) := by
    rw [Finset.prod_subtype_eq_prod_filter (fun k => e (d k)),Finset.prod_filter,
      ← Finset.prod_const,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
    · split
      · next hk => exact he₀ ⟨k,hk⟩
      · exact zero_le_one
    · have hE := (p.envelope_pos (ρ := ρ) (hd k)).le
      split
      · next hk =>
        refine ((div_le_iff₀ (Real.sqrt_pos.mpr (p.pos _))).mpr (hsp _ hk).pay).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE)
      · next hk =>
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          ((le_max_right B _).trans (le_max_right 1 _)) hE)
        rw [div_mul_eq_mul_div,one_le_div hb]
        refine (Profile.envelope_floor (hd k)).trans (mul_le_mul_of_nonneg_right ?_ hE)
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : d k ≤ t)) hρ
  have hfin := hL J (O ⊕ (U ⊕ U)) _ _ _ _ _ ((hK' loadedJ).relax le_rfl le_rfl (le_max_left L 1))
    (X.subtype fun k => t ≤ d k) (Y.subtype fun k => t ≤ d k) P' Q' dX dP (by
      have := hc X
      have := hc Y
      simp only [P',Q',Finset.card_disjSum]
      omega)
  have hloose (A : Finset J) (R : Finset (O ⊕ (U ⊕ U))) :
      loose (A.val.map .fix + A.val.map .fix + R.val.map .free : Multiset (Growth.Leg J _)) = R.val := by
    rw [loose_add,loose_add,loose_zero (P := A.val.map .fix) (by simp),zero_add,zero_add,loose,
      Multiset.filterMap_map]
    exact Multiset.filterMap_some _
  have hload (A : Finset J) (R : Finset (O ⊕ (U ⊕ U))) :
      (A.val.map .fix + A.val.map .fix + R.val.map .free : Multiset (Growth.Leg J _)).map
        (load (fun k : J => x k.val) φ fun k => s (d k.val)) =
      doubledWindow (fun k : J => x k.val) φ A R := by
    simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,load,doubledWindow]
  rw [loaded,ite_eq_left (.inl ⟨(hloose _ _).le,(hloose _ _).le⟩),hload,hload] at hfin
  rw [he X P,he Y Q]
  refine hfin.trans ?_
  rw [Finset.prod_union dX,Finset.prod_union dP]
  have h₁ : (∏ o ∈ P', ω o) * ∏ o ∈ Q', ω o = ∏ o ∈ P ∪ Q, w o := by
    rw [Finset.prod_union hP]
    simp [ω,P',Q',Finset.prod_disjSum]
  have h₃ (X : Finset I) : 0 ≤ ∏ k ∈ X, envelope i j ν ρ (d k) :=
    Finset.prod_nonneg fun k _ => (p.envelope_pos (hd k)).le
  have hT₀ : 0 ≤ T := zero_le_one.trans hT₁
  rw [h₁]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun o _ => rd.weight o)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  refine (mul_le_mul (half X) (half Y) (Finset.prod_nonneg fun k _ => he₀ k)
    (mul_nonneg (by positivity) (h₃ X))).trans ?_
  rw [Finset.prod_union hX,mul_mul_mul_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT₁ (by omega))
    (mul_nonneg (h₃ X) (h₃ Y))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
