module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Start

/-! The frozen matrix before the first report, with and without a label, positive/controller.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory Endpoint

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The label is an interval, or there is no label. -/
def Within {S : Finset Site} (I : Option (Set ↥S)) (t : ℤ) (u : ℝ) (R : ℕ) : Prop :=
  I.elim (t = 0 ∧ u = 1) fun I => I ⊆ band S t u R

theorem within_first {s w : ℝ} (hw : w ≤ 1) {R r : ℕ} (hr : 0 < r) {I : Option (Set ↥(slab s w R))}
    {t : ℤ} {u : ℝ} (hI : Within I t u R) {x : Fin r → ↥(slab s w R)} (hx : Marked I x) :
    x ⟨0,hr⟩ ∈ band (slab s w R) t u R := by
  rcases I with _ | I
  · obtain ⟨rfl,rfl⟩ := hI
    obtain ⟨-,h0,h1,-⟩ := mem_slab.mp (x ⟨0,hr⟩).property
    refine ⟨h0,h1.trans ?_⟩
    rw [Int.cast_zero,zero_add]
    exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg R)
  · obtain ⟨_,h⟩ := hx
    exact hI h

open scoped Classical in
/-- The low orders. -/
theorem first_low (hN : 2 ≤ N.val) (hij : i ≠ j) {R r : ℕ} (hr : 0 < r) {s w : ℝ} (hs : s ≤ 1)
    (hw : w ≤ 1) {g₀ g : SpinConfiguration N → ℝ} (hg₀ : Integrable g₀ ν.toMeasure)
    (h1 : ∀ σ, 0 ≤ g₀ σ ∧ g₀ σ ≤ 1) (hz : 1/2 ≤ ∫ σ, g σ ∂ν.toMeasure)
    {I : Option (Set ↥(slab s w R))} {t : ℤ} {u : ℝ} (hI : Within I t u R) {b : ℝ}
    (h : Schatten.norm 4 (gram (state ν.toMeasure) fun x : {x : Fin r → ↥(slab 1 w R) //
      x ⟨0,hr⟩ ∈ band (slab 1 w R) t u R} => Tensor.third (tilted ν.toMeasure g)
        (scaled i j ν R (slab 1 w R)) x.val) ^ (1/2 : ℝ) ≤ b) :
    Schatten.norm 4 (Matrix.of fun x y : {x : Fin r → ↥(slab s w R) // Marked I x} =>
      startTable i j ν R (slab s w R) g₀ g r x.val r y.val) ^ (1/2 : ℝ) ≤ 2 * b := by
  have hS : slab s w R ⊆ slab 1 w R := slab_mono hs le_rfl
  let f (x : {x : Fin r → ↥(slab s w R) // Marked I x}) : {x : Fin r → ↥(slab 1 w R) //
      x ⟨0,hr⟩ ∈ band (slab 1 w R) t u R} :=
    ⟨fun b => ⟨(x.val b).val,hS (x.val b).property⟩,within_first hw hr hI x.property⟩
  have hf : Function.Injective f := fun x y k => by
    refine Subtype.ext (funext fun b => Subtype.ext ?_)
    have k₁ := congrFun (congrArg Subtype.val k) b
    exact congrArg (fun z => z.val) k₁
  have h₂ := level_le (i := i) (j := j) (ν := ν) (R := R) hN hij (S := slab s w R) (S' := slab 1 w R)
    (w := fun _ => 1) hg₀ (integrable_const 1) (fun σ => (h1 σ).1) (c := 2) (by norm_num) hz
    (fun σ => by linarith [(h1 σ).2]) (fun _ => 1) (fun x : {x : Fin r → ↥(slab s w R) // Marked I x} => x.val)
    (fun y : {x : Fin r → ↥(slab 1 w R) // x ⟨0,hr⟩ ∈ band (slab 1 w R) t u R} => y.val) hf
    fun _ _ => rfl
  simp only [one_mul] at h₂
  have hb : 0 ≤ b := (Real.rpow_nonneg (Schatten.norm_nonneg _ _) _).trans h
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact h₂.trans ((mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)).trans
    (mul_le_mul_of_nonneg_right h2 hb))

open scoped Classical in
/-- The high orders. -/
theorem first_high (hN : 2 ≤ N.val) (hij : i ≠ j) {R r L : ℕ} (hr : 0 < r) {A s w : ℝ}
    (hw : w ≤ 1) {g₀ g ζ : SpinConfiguration N → ℝ} (hg₀ : Integrable g₀ ν.toMeasure)
    (hζ : Integrable ζ ν.toMeasure) (h1 : ∀ σ, 0 ≤ g₀ σ) (hgζ : ∀ σ, g₀ σ ≤ 2 * ζ σ)
    (hz : 1/2 ≤ ∫ σ, g σ ∂ν.toMeasure) {I : Option (Set ↥(slab s w R))} {t : ℤ} {u : ℝ}
    (hI : Within I t u R) {b : ℝ}
    (h : Schatten.norm 4 (gram (fun F => ∫ σ, ζ σ * F σ ∂ν.toMeasure)
      fun (x : {x : Fin r → ↥(slab s w R) // x ⟨0,hr⟩ ∈ band (slab s w R) t u R}) σ =>
        Real.sqrt (shape A L R x.val) * Tensor.third (tilted ν.toMeasure g)
          (scaled i j ν R (slab s w R)) x.val σ) ^ (1/2 : ℝ) ≤ b) :
    Schatten.norm 4 (Matrix.of fun x y : {x : Fin r → ↥(slab s w R) // Marked I x} =>
      √(shape A L R x.val) * √(shape A L R y.val) *
        startTable i j ν R (slab s w R) g₀ g r x.val r y.val) ^ (1/2 : ℝ) ≤ 2 * b := by
  let f (x : {x : Fin r → ↥(slab s w R) // Marked I x}) : {x : Fin r → ↥(slab s w R) //
      x ⟨0,hr⟩ ∈ band (slab s w R) t u R} := ⟨x.val,within_first hw hr hI x.property⟩
  have hf : Function.Injective f := fun x y k => Subtype.ext (congrArg (fun z => z.val) k)
  have h₂ := level_le (i := i) (j := j) (ν := ν) (R := R) hN hij (S := slab s w R) (S' := slab s w R)
    (w := ζ) hg₀ hζ h1 (c := 4) (by norm_num) hz (fun σ => by linarith [hgζ σ])
    (fun y => √(Shape.weight A L R fun a => (y a 0).toNat))
    (fun x : {x : Fin r → ↥(slab s w R) // Marked I x} => x.val)
    (fun y : {x : Fin r → ↥(slab s w R) // x ⟨0,hr⟩ ∈ band (slab s w R) t u R} => y.val) hf
    fun _ _ => rfl
  have h2 : √4 = (2:ℝ) := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [h2] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- The frozen matrix before the first report. With a label it is small with the width of the
label, and without a label it is bounded. -/
theorem first_norm_with_loss (h : Setting β ν i j) (hs : CumulantStart i j ν) (hl : CumulantLow i j ν)
    (ht : TerminalStart i j ν) : ∃ c > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀,
      ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β' > (0:ℝ), ∃ η₁ > 0, ∀ b > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∀ C₀ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R => ∀ s : ℝ, 0 < s → s ≤ 1 →
          let S := slab s ((n:ℝ)^(-a)) R
          let L := firstOrder κ n
          let J := lastOrder A R
          ∃ ζ : ℕ → SpinConfiguration N → ℝ, (∀ r, Measurable (ζ r)) ∧
            (∀ r σ, ζ r σ = 0 ∨ ζ r σ = 1) ∧
            (∑ r ∈ Icc L J, ∫ σ, (1 - ζ r σ) ∂ν.toMeasure) ≤ Real.exp (-((n:ℝ)^κ)^β') ∧
            ∀ g g₀ : SpinConfiguration N → ℝ, Measurable g → Measurable g₀ →
              (∀ σ, 0 ≤ g σ ∧ g σ ≤ g₀ σ ∧ g₀ σ ≤ 1) →
              1 - ∫ σ, g σ ∂ν.toMeasure ≤ Real.exp (-((n:ℝ)^κ)^b) →
              (∀ r, L ≤ r → r ≤ J → ∀ σ, g₀ σ ≤ 2 * ζ r σ) →
              ∀ (K m : ℕ) (site : Fin K → ↥S) (v : ℝ), 0 < v → ((n:ℝ)^(-a))^c / v ≤ 1/2 →
                (∀ r, L ≤ r → r ≤ J → (r:ℝ) ^ (-0.03 : ℝ) ≤ v) →
                ∀ (I : Option (Set ↥S)) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → Within I t u R →
                  Schatten.norm 4 (markedMatrix I I (pairMatrix (J := J) site m A L R
                    (fun x => (x.val 0).toNat) v fun _ => startTable i j ν R S g₀ g)) ^ (1/2 : ℝ) ≤
                      (I.elim 2 fun _ => 0) + 4 * (((n:ℝ)^(-a))^c / v) * u^c +
                        4 * (1/2)^L * u ^ (1/16 : ℝ) := by
  classical
  have hN : 2 ≤ N.val := by have := h.lower; omega
  obtain ⟨A₁,η₁,hη₁,h₁⟩ := start_short hs hl
  obtain ⟨c,hc,η₂,hη₂,h₂⟩ := hs
  refine ⟨c,hc,fun a ha ha1 => ?_⟩
  obtain ⟨A₂,h₃⟩ := ht a ha ha1
  obtain ⟨κ₂,hκ₂,h₂⟩ := h₂ a ha ha1
  refine ⟨max A₁ A₂,fun A hA => ?_⟩
  obtain ⟨κ₁,hκ₁,h₁⟩ := h₁ A ((le_max_left _ _).trans hA) a ha ha1
  obtain ⟨κ₃,hκ₃,h₃⟩ := h₃ A ((le_max_right _ _).trans hA)
  refine ⟨min κ₁ (min κ₂ κ₃),lt_min hκ₁ (lt_min hκ₂ hκ₃),fun κ hκ hκ' => ?_⟩
  have hκ₁' := hκ'.trans (min_le_left _ _)
  have hκ₂' := hκ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₃' := hκ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨β',hβ,η₃,hη₃,h₃⟩ := h₃ κ hκ hκ₃'
  refine ⟨β',hβ,min η₁ (min η₂ η₃),lt_min hη₁ (lt_min hη₂ hη₃),fun b hb η hη hη' C₀ => ?_⟩
  obtain ⟨n₁,h₁⟩ := h₁ κ hκ hκ₁' b hb η hη (hη'.trans (min_le_left _ _)) C₀
  obtain ⟨n₂,h₂⟩ := h₂ κ hκ hκ₂' b hb η hη
    (hη'.trans ((min_le_right _ _).trans (min_le_left _ _))) C₀
  obtain ⟨n₃,h₃⟩ := h₃ η hη (hη'.trans ((min_le_right _ _).trans (min_le_right _ _))) C₀
  obtain ⟨n₄,hn₄⟩ := (((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 ((4 * Real.exp 1) ^ ((0.14 : ℝ)⁻¹)))).exists_forall_of_atTop
  refine ⟨max (max n₁ n₂) (max n₃ n₄),fun n hn => ?_⟩
  obtain ⟨R₁,h₁⟩ := h₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨R₂,h₂⟩ := h₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨R₃,h₃⟩ := h₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hnκ := hn₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnκ1 : 1 ≤ (n:ℝ)^κ := (le_max_left _ _).trans hnκ
  have hL : 1 ≤ firstOrder κ n := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith)).ne'
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Nat.cast_zero,Real.zero_rpow hκ.ne'] at hnκ1
      linarith
    · exact hn0
  have hw1 : (n:ℝ)^(-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn0) (by linarith)
  have hw0 : 0 ≤ (n:ℝ)^(-a) := by positivity
  refine ⟨max R₁ (max R₂ R₃),fun R hR hrec s hs0 hs1 => ?_⟩
  obtain ⟨ζ,hζ,hζ',hζs,h₃⟩ := h₃ R ((le_max_right _ _).trans ((le_max_right _ _).trans hR)) hrec s hs0 hs1
  refine ⟨ζ,hζ,hζ',hζs,fun g g₀ hg hg₀ hgg hg1 hgζ K m site v hv hxv hvr I t u hu hu1 hI => ?_⟩
  have hgi (f : SpinConfiguration N → ℝ) (hf : Measurable f) (hf' : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) :
      Integrable f ν.toMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf' σ).1]
      exact (hf' σ).2)
  have hg' (σ) : 0 ≤ g σ ∧ g σ ≤ 1 := ⟨(hgg σ).1,(hgg σ).2.1.trans (hgg σ).2.2⟩
  have hg₀' (σ) : 0 ≤ g₀ σ ∧ g₀ σ ≤ 1 := ⟨(hgg σ).1.trans (hgg σ).2.1,(hgg σ).2.2⟩
  have hz : 1/2 ≤ ∫ σ, g σ ∂ν.toMeasure := by
    have k₁ : (1:ℝ) ≤ ((n:ℝ)^κ)^b := Real.one_le_rpow hnκ1 hb.le
    have k₂ : Real.exp (-((n:ℝ)^κ)^b) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have k₃ := Real.exp_neg_one_lt_d9
    norm_num at k₃ ⊢
    linarith
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  let H : ↥(slab s ((n:ℝ)^(-a)) R) → ℕ := fun x => (x.val 0).toNat
  let f (r : ℕ) (x : Fin r → ↥(slab s ((n:ℝ)^(-a)) R)) : ℝ :=
    if r < firstOrder κ n then 1 else √(Shape.weight A (firstOrder κ n) R (H ∘ x))
  have hf0 (r) (x : Fin r → ↥(slab s ((n:ℝ)^(-a)) R)) : 0 < f r x := by
    simp only [f]
    split_ifs
    · exact one_pos
    · exact Real.sqrt_pos.mpr Shape.weight_pos
  have hfw (r) (x : Fin r → ↥(slab s ((n:ℝ)^(-a)) R)) :
      Shape.weight A (firstOrder κ n) R (H ∘ x) ≤ f r x ^ 2 := by
    simp only [f]
    split_ifs
    · rw [one_pow]
      exact Shape.weight_le_one
    · rw [Real.sq_sqrt Shape.weight_pos.le]
  let b (r : ℕ) : ℝ := if r = 0 then I.elim 2 fun _ => 0 else if r < firstOrder κ n then
    (((n:ℝ)^(-a))^c)^r * (2 * u^c) else (r:ℝ) ^ (0.4 * (r:ℝ)) * (2 * u ^ (1/16 : ℝ))
  have key := initial_norm (J := lastOrder A R) (site := site) (m := m) (A := A) (L := firstOrder κ n)
    (T := R) H hv I (Γ := startTable i j ν R (slab s ((n:ℝ)^(-a)) R) g₀ g)
    (marked_pos H v I (kernel_start hN h.ne R _ (hgi g₀ hg₀ hg₀') (fun σ => (hg₀' σ).1) (by linarith)))
    hf0 hfw (b := b) (fun r hr => ?_)
  · refine key.trans ((initial_sum (b := b) hL (by positivity : 0 ≤ ((n:ℝ)^(-a))^c) hv hxv
      (p := 2 * u^c) (q := 2 * u ^ (1/16 : ℝ)) (by positivity) (by positivity) (fun r h1 h2 => ?_)
      (fun r h1 h2 => ?_) fun r h1 h2 => ⟨hvr r h1 h2,?_⟩).trans (le_of_eq ?_))
    · simp only [b]
      rw [ite_eq_right (by omega),ite_eq_left h2]
    · simp only [b]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    · have k₁ : (4 * Real.exp 1) ^ ((0.14 : ℝ)⁻¹) ≤ r :=
        ((le_max_right _ _).trans hnκ).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
      have k₂ := Real.rpow_le_rpow (by positivity) k₁ (by norm_num : (0:ℝ) ≤ 0.14)
      rwa [← Real.rpow_mul (by positivity),inv_mul_cancel₀ (by norm_num),Real.rpow_one] at k₂
    · simp only [b,ite_true]
      ring
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [b,f,ite_true,one_mul,show 0 < firstOrder κ n from hL]
      exact start_empty (hgi g₀ hg₀ hg₀') hg₀' hz I
    · by_cases hrL : r < firstOrder κ n
      · simp only [b,f,hrL,ite_true,one_mul,hr0.ne',ite_false]
        have hrn : (r:ℝ) ≤ (n:ℝ)^κ := (Nat.lt_ceil.mp hrL).le
        have k₁ := (h₂ R ((le_max_left _ _).trans ((le_max_right _ _).trans hR)) hrec g hg hg' hg1
          t u hu hu1).2 r hr0 hrn ⟨0,hr0⟩
        have k₂ := first_low hN h.ne hr0 hs1 hw1 (hgi g₀ hg₀ hg₀') hg₀' hz hI k₁
        refine k₂.trans (le_of_eq ?_)
        rw [Real.rpow_mul hw0,Real.rpow_natCast]
        ring
      · simp only [b,f,hrL,hr0.ne',ite_false]
        have k₁ := h₃ r (not_lt.mp hrL) hr g hg hg' (by linarith) (fun σ =>
          (hgg σ).2.1.trans (hgζ r (not_lt.mp hrL) hr σ))
          (h₁ R ((le_max_left _ _).trans hR) hrec s hs1 g hg hg' hg1 r (not_lt.mp hrL) hr)
          ⟨0,hr0⟩ t u hu hu1
        have hζi : Integrable (ζ r) ν.toMeasure := hgi (ζ r) (hζ r) fun σ => by
          rcases hζ' r σ with k | k <;> rw [k] <;> norm_num
        have k₂ := first_high hN h.ne hr0 hw1 (hgi g₀ hg₀ hg₀') hζi (fun σ => (hg₀' σ).1)
          (hgζ r (not_lt.mp hrL) hr) hz hI k₁
        refine k₂.trans (le_of_eq ?_)
        ring

/-- The frozen matrix before the first report. With a label it is small with the width of the
label, and without a label it is bounded. -/
theorem first_norm (h : Setting β ν i j) (hs : CumulantStart i j ν) (hl : CumulantLow i j ν)
    (ht : TerminalStart i j ν) : ∃ c > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀,
      ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β' > (0:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∀ C₀ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R => ∀ s : ℝ, 0 < s → s ≤ 1 →
          let S := slab s ((n:ℝ)^(-a)) R
          let L := firstOrder κ n
          let J := lastOrder A R
          ∃ ζ : ℕ → SpinConfiguration N → ℝ, (∀ r, Measurable (ζ r)) ∧
            (∀ r σ, ζ r σ = 0 ∨ ζ r σ = 1) ∧
            (∑ r ∈ Icc L J, ∫ σ, (1 - ζ r σ) ∂ν.toMeasure) ≤ Real.exp (-((n:ℝ)^κ)^β') ∧
            ∀ g g₀ : SpinConfiguration N → ℝ, Measurable g → Measurable g₀ →
              (∀ σ, 0 ≤ g σ ∧ g σ ≤ g₀ σ ∧ g₀ σ ≤ 1) →
              1 - ∫ σ, g σ ∂ν.toMeasure ≤ Real.exp (-((n:ℝ)^κ)^β') →
              (∀ r, L ≤ r → r ≤ J → ∀ σ, g₀ σ ≤ 2 * ζ r σ) →
              ∀ (K m : ℕ) (site : Fin K → ↥S) (v : ℝ), 0 < v → ((n:ℝ)^(-a))^c / v ≤ 1/2 →
                (∀ r, L ≤ r → r ≤ J → (r:ℝ) ^ (-0.03 : ℝ) ≤ v) →
                ∀ (I : Option (Set ↥S)) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → Within I t u R →
                  Schatten.norm 4 (markedMatrix I I (pairMatrix (J := J) site m A L R
                    (fun x => (x.val 0).toNat) v fun _ => startTable i j ν R S g₀ g)) ^ (1/2 : ℝ) ≤
                      (I.elim 2 fun _ => 0) + 4 * (((n:ℝ)^(-a))^c / v) * u^c +
                        4 * (1/2)^L * u ^ (1/16 : ℝ) := by
  obtain ⟨c,hc,h₁⟩ := first_norm_with_loss h hs hl ht
  refine ⟨c,hc,fun a ha ha1 => ?_⟩
  obtain ⟨A₀,h₂⟩ := h₁ a ha ha1
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨κ₀,hκ₀,h₃⟩ := h₂ A hA
  refine ⟨κ₀,hκ₀,fun κ hκ hκ' => ?_⟩
  obtain ⟨β',hβ',η₁,hη₁,h₄⟩ := h₃ κ hκ hκ'
  exact ⟨β',hβ',η₁,hη₁,h₄ β' hβ'⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
