module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Match
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Level

/-! The bounds on the pieces of a segment as bounds of the current rows of a group and of their
losses, positive/controller.md, the section on the source of the input for fixed rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory

namespace Schatten

variable {n : Type} [Fintype n] [DecidableEq n] {K W : ℕ} {p β : ℝ}

open scoped Classical in
/-- One matrix above all the steps, from one matrix for each piece. -/
theorem pieces_upper (hp : 1 < p) (hβ : 0 ≤ β) {A : Fin K → Matrix n n ℝ} (hA : ∀ l, (A l).PosSemidef)
    (act : Fin K → Prop) (piece : Fin K → ℕ) (hW : ∀ l, piece l < W)
    (h : ∀ w, ∃ M, norm p M ≤ β ∧ ∀ l, act l → piece l = w → Below (A l) M) :
    ∃ U : Matrix n n ℝ, U.PosSemidef ∧ norm p U ≤ W * β ∧ ∀ l, act l → Below (A l) U := by
  have h₁ (w : ℕ) : ∃ M : Matrix n n ℝ, M.PosSemidef ∧ norm p M ≤ β ∧
      ∀ l, act l → piece l = w → Below (A l) M := by
    obtain ⟨M,hM,hM'⟩ := h w
    by_cases h₂ : ∃ l, act l ∧ piece l = w
    · obtain ⟨l,hl,hw⟩ := h₂
      have h₃ := Matrix.PosSemidef.add (hM' l hl hw) (hA l)
      rw [sub_add_cancel] at h₃
      exact ⟨M,h₃,hM,hM'⟩
    · exact ⟨0,Matrix.PosSemidef.zero,by rwa [norm_zero hp],fun l hl hw => absurd ⟨l,hl,hw⟩ h₂⟩
  choose M hM hM' hM'' using h₁
  refine ⟨∑ w ∈ range W, M w,Matrix.posSemidef_sum _ fun w _ => hM w,?_,fun l hl => ?_⟩
  · refine (norm_sum_le hp _ _).trans ((sum_le_sum fun w _ => hM' w).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  · refine (hM'' (piece l) l hl rfl).trans ?_
    rw [Below,← add_sum_erase _ _ (mem_range.mpr (hW l)),add_sub_cancel_left]
    exact Matrix.posSemidef_sum _ fun w _ => hM w

/-- The losses of all the steps, from the losses on each piece. -/
theorem pieces_loss (hp : 1 < p) (B : Fin K → Matrix n n ℝ) (act : Fin K → Prop)
    [DecidablePred act] (piece : Fin K → ℕ)
    (hW : ∀ l, piece l < W)
    (h : ∀ w, norm p (∑ l, if act l ∧ piece l = w then B l else 0) ≤ β) :
    norm p (∑ l, if act l then B l else 0) ≤ W * β := by
  have h₁ : ∑ l, (if act l then B l else 0) =
      ∑ w ∈ range W, ∑ l, if act l ∧ piece l = w then B l else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_eq_single_of_mem (piece l) (mem_range.mpr (hW l))]
    · simp
    · intro w _ hw
      exact ite_eq_right fun k => hw k.2.symm
  rw [h₁]
  refine (norm_sum_le hp _ _).trans ((sum_le_sum fun w _ => h w).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

/-- Fewer positive terms have a smaller norm. -/
theorem norm_part_sum_le (hp : 1 ≤ p) {B : Fin K → Matrix n n ℝ} (hB : ∀ l, (B l).PosSemidef)
    {P Q : Fin K → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ l, P l → Q l) :
    norm p (∑ l, if P l then B l else 0) ≤ norm p (∑ l, if Q l then B l else 0) := by
  have h0 (P : Prop) [Decidable P] (l : Fin K) : (if P then B l else 0).PosSemidef := by
    split_ifs
    · exact hB l
    · exact Matrix.PosSemidef.zero
  refine norm_mono hp (Matrix.posSemidef_sum _ fun l _ => h0 _ l) ?_
  rw [Below,← sum_sub_distrib]
  refine Matrix.posSemidef_sum _ fun l _ => ?_
  by_cases h₁ : P l
  · rw [ite_eq_left h₁,ite_eq_left (h l h₁),sub_self]
    exact Matrix.PosSemidef.zero
  · rw [ite_eq_right h₁,sub_zero]
    exact h0 _ l

end Schatten

/-- The correction only uses the means of the products of the readings. -/
theorem third_congr {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Q : V → Ω → ℝ}
    (hQ : ∀ a, Ladder.Walk.Tame μ (Q a)) {E E' : (Ω → ℝ) → ℝ}
    (h : ∀ F, Ladder.Walk.Tame μ F → E F = E' F) {r : ℕ} (x : Fin r → V) :
    Tensor.third E Q x = Tensor.third E' Q x := by
  have h₁ : Table.Partition.moment E (fun i => Q (x i)) = Table.Partition.moment E' fun i => Q (x i) :=
    funext fun B => h _ (Ladder.Walk.Tame.prod B fun i => hQ (x i))
  have h₂ (B : Finset (Fin r)) : Tensor.cumulant E (fun i => Q (x i)) B =
      Tensor.cumulant E' (fun i => Q (x i)) B := by
    rw [← Table.Partition.cumul_apply,← Table.Partition.cumul_apply,Table.Partition.cumul,
      Table.Partition.cumul,h₁]
  simp only [Tensor.third,h₂]

namespace Report

variable {N : ℕ+} {S : Finset Site} {K : ℕ} {P : Protocol ↥S K} {q : ↥S → SpinConfiguration N → ℝ}
  {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ] {I : Type}
  {pass : I → Record K → SpinConfiguration N → ℝ} {g : ℕ → Record K → SpinConfiguration N → ℝ}
  (h : Keeping P q pass g) (hq : Regular q μ)

include h hq in
/-- The mean with the density of the kept event is the kept mean. -/
theorem dense_kept (k : ℕ) (ξ : Record K) {F : SpinConfiguration N → ℝ} (hF : Ladder.Walk.Tame μ F) :
    denseMean P q μ k ξ (P.ahead q k (g K) ξ) F = P.kept q μ (g K) k (fun _ => F) ξ := by
  have hG (ξ) := indicator_integrable (μ := μ) (h.indicator K) (h.measurable K) ξ
  have hG' (ξ) : Integrable (P.ahead q k (g K) ξ) μ :=
    Integrable.of_bound (Screen.ahead_measurable hq (fun ξ => (hG ξ).aestronglyMeasurable) k ξ) 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Screen.ahead_nonneg hq fun ξ => (indicator_mem (h.indicator K) ξ ω).1)]
        exact Screen.ahead_le_one hq fun ξ => (indicator_mem (h.indicator K) ξ ω).2)
  have key {F : SpinConfiguration N → ℝ} (hF : Ladder.Walk.Tame μ F) :
      P.cond q μ k (fun _ σ => P.ahead q k (g K) ξ σ * F σ) ξ = P.cond q μ k (fun ξ σ => g K ξ σ * F σ) ξ := by
    rw [← Screen.cond_ahead (Ψ := fun _ => F) hq (fun ω => known_const (F ω)) (fun ξ => hF.integrable (hG ξ))
      fun ξ => hF.integrable (hG' ξ),P.cond_eq,P.cond_eq]
    congr 1
    refine sum_congr rfl fun ξ' hξ' => ?_
    have h₁ : P.ahead q k (g K) ξ = P.ahead q k (g K) ξ' :=
      funext fun ω => Screen.known_ahead P q (g K) ω ξ ξ' (mem_block.mp hξ')
    rw [h₁]
  have h₁ := key (Ladder.Walk.Tame.const 1)
  simp only [mul_one] at h₁
  rw [denseMean,Protocol.kept,key hF]
  congr 1

variable {i j : Fin N} {R r L : ℕ} {A v : ℝ} {p : ℤ} {e : Fin r} {J' : Set ↥S}

/-- The weight of a table of a group. -/
def groupHeight (A : ℝ) (L R : ℕ) (v : ℝ) {S : Finset Site} {r : ℕ} (x : Fin r → ↥S) : ℝ :=
  Real.sqrt (shape A L R x) / (Real.sqrt (r.factorial) * v ^ r)

include hq in
/-- The current pair tables of a group lie below the second moments with the test. -/
theorem group_current {ν : ProbabilityMeasure (SpinConfiguration N)} (hμ : μ = ν.toMeasure)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (b : I) (hp : ∀ b ξ ω, pass b ξ ω = 0 ∨ pass b ξ ω = 1)
    (hpm : ∀ b ξ, Measurable (pass b ξ)) {k : ℕ} (hk : k ≤ K) (ξ : Record K)
    (hc : 1/2 ≤ P.cond q μ k (g K) ξ) [Fintype {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}] :
    Schatten.Below (Endpoint.groupMatrix
        (fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val)
        (fun x => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S)) ((h.walk hq).pairTable (scaled i j ν R S) k ξ))
      ((4:ℝ) • gram (fun F => P.cond q μ k (fun ξ' σ => pass b ξ' σ * F σ) ξ)
        (groupTable A L R v p (scaled i j ν R S) (denseMean P q μ k ξ (P.ahead q k (g K) ξ)) e J')) := by
  subst hμ
  have hQ := tame_scaled (ν := ν) hN hij R S
  let W := h.walk hq
  let X (x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}) (σ : SpinConfiguration N) : ℝ :=
    groupHeight A L R v x.val * Tensor.third (W.mean k ξ) (scaled i j ν R S) x.val σ
  have hX (x) : Ladder.Walk.Tame ν.toMeasure (X x) :=
    (Ladder.Walk.Tame.const _).mul (Ladder.Walk.tame_third hQ _ _)
  have hE (F) (hF : Ladder.Walk.Tame ν.toMeasure F) :
      W.mean k ξ F = denseMean P q ν.toMeasure k ξ (P.ahead q k (g K) ξ) F := by
    rw [dense_kept h hq k ξ hF]
    exact keep_mean h hq k ξ hF
  have hT (x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}) : groupTable A L R v p
      (scaled i j ν R S) (denseMean P q ν.toMeasure k ξ (P.ahead q k (g K) ξ)) e J' x = X x := by
    funext σ
    simp only [X,groupTable,groupHeight,third_congr hQ hE]
  have hpi (ξ) := indicator_integrable (μ := ν.toMeasure) (hp b) (hpm b) ξ
  have hw : Integrable (fun σ => W.shadow k ξ σ / W.mass k ξ) ν.toMeasure :=
    (W.shadow_integrable k ξ).div_const _
  have key := Schatten.moment_below hw ((mark_integrable (P := P) hq k hpi ξ).const_mul 4)
    (shadow_le h hq b (fun b ξ ω => (indicator_mem (hp b) ξ ω).1) hk ξ hc) hX
  have e₁ : Endpoint.groupMatrix
      (fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val)
      (fun x => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S)) (W.pairTable (scaled i j ν R S) k ξ) =
        Matrix.of fun x y => ∫ σ, W.shadow k ξ σ / W.mass k ξ * (X x σ * X y σ) ∂ν.toMeasure := by
    ext x y
    simp only [Endpoint.groupMatrix,Matrix.of_apply,Ladder.Walk.pairTable,Ladder.Walk.wide,
      Ladder.Walk.reading]
    rw [← mul_div_assoc,← integral_const_mul,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [X]
    ring
  have e₂ : (4:ℝ) • gram (fun F => P.cond q ν.toMeasure k (fun ξ' σ => pass b ξ' σ * F σ) ξ)
      (groupTable A L R v p (scaled i j ν R S) (denseMean P q ν.toMeasure k ξ (P.ahead q k (g K) ξ)) e J') =
        Matrix.of fun x y => ∫ σ, 4 * P.mark q ν.toMeasure k (pass b) ξ σ * (X x σ * X y σ) ∂ν.toMeasure := by
    ext x y
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    simp only [gram,Matrix.of_apply,hT]
    rw [cond_mark hq k hpi ((hX x).mul (hX y)),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  change Schatten.Below (Endpoint.groupMatrix _ _ (W.pairTable (scaled i j ν R S) k ξ)) _
  rw [e₁,e₂]
  exact key

include hq in
/-- The losses of the pair tables of a group are the second moments with the lost weight. -/
theorem group_losses {ν : ProbabilityMeasure (SpinConfiguration N)} (hμ : μ = ν.toMeasure)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (k : Fin K) (ξ : Record K) :
    Endpoint.groupMatrix
        (fun x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'} => groupHeight A L R v x.val)
        (fun x => (⟨r,x.val⟩ : Ladder.Walk.Entry ↥S)) ((h.walk hq).lossTable (scaled i j ν R S) k ξ) =
      gram (fun F => P.lossMean q μ g (g K) k F ξ)
        (groupTable A L R v p (scaled i j ν R S)
          (denseMean P q μ (k.val+1) ξ (P.ahead q (k.val+1) (g K) ξ)) e J') := by
  subst hμ
  have hQ := tame_scaled (ν := ν) hN hij R S
  let W := h.walk hq
  have hE (F) (hF : Ladder.Walk.Tame ν.toMeasure F) :
      W.mean (k.val+1) ξ F = denseMean P q ν.toMeasure (k.val+1) ξ (P.ahead q (k.val+1) (g K) ξ) F := by
    rw [dense_kept h hq (k.val+1) ξ hF]
    exact keep_mean h hq (k.val+1) ξ hF
  ext x y
  let X (x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}) (σ : SpinConfiguration N) : ℝ :=
    groupHeight A L R v x.val * Tensor.third (W.mean (k.val+1) ξ) (scaled i j ν R S) x.val σ
  have hX (x) : Ladder.Walk.Tame ν.toMeasure (X x) :=
    (Ladder.Walk.Tame.const _).mul (Ladder.Walk.tame_third hQ _ _)
  have hT (x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ J'}) : groupTable A L R v p
      (scaled i j ν R S) (denseMean P q ν.toMeasure (k.val+1) ξ (P.ahead q (k.val+1) (g K) ξ)) e J' x =
        X x := by
    funext σ
    simp only [X,groupTable,groupHeight,third_congr hQ hE]
  simp only [gram,Matrix.of_apply,hT]
  rw [← keep_lost h hq k ξ ((hX x).mul (hX y))]
  simp only [Endpoint.groupMatrix,Matrix.of_apply,Ladder.Walk.lossTable,Ladder.Walk.lost,
    Ladder.Walk.reading]
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [X,W]
  ring

end Report

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
