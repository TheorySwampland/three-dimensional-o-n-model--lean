module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Tube
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Change

/-! Translations of the third-order center. Each term is a product of a smaller
table, the exponential of the low correction, and a diagonal contraction independent
of time. See slow/cap.md (4)–(6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory

open Table.Partition (Family kept meanTable)

variable {r R L : ℕ} {B D : Finset (Fin r)} {S : Finset Site} {A : ℝ} {p : ℤ}
  {V W Ω : Type} {Q : V → Ω → ℝ} {M : Fin r → V → Prop} {e : Fin r}
  {E E' : W → (Ω → ℝ) → ℝ} {u : ℝ}

theorem height_pos (A : ℝ) (L R r : ℕ) (p : ℤ) {B : Finset (Fin r)} (x : ↥B → ↥S) :
    0 < height A L R r p x := Real.sqrt_pos.2 (Real.exp_pos _)

theorem height_split (h : D ⊆ B) (x : ↥B → ↥S) :
    height A L R r p x ≤ height A L R r p (split h x).2 := by
  refine Real.sqrt_le_sqrt (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right ?_ R.cast_nonneg)))
  let f : ↥(B \ D) ↪ ↥B := ⟨fun i => ⟨i,sdiff_subset i.2⟩,fun _ _ he =>
    Subtype.ext (congrArg (fun a : ↥B => a.val) he)⟩
  exact sum_le_sum fun t _ => Shape.load_mono _ _
    (Shape.above_comp (h := fun i : ↥B => ((x i).val 0).toNat) f t)

/-- The center difference on all nonempty subblocks of the first three degrees. -/
def Shift [Fintype V] [DecidableEq V] (Q : V → Ω → ℝ) (M : Fin r → V → Prop)
    (e : Fin r) (u : ℝ) (E E' : W → (Ω → ℝ) → ℝ) : Prop :=
  ∀ B : Finset (Fin r), B.Nonempty → #B ≤ 3 →
    Major (fun t x => mask M B x * (Tensor.joint (E t) Q x - Tensor.joint (E' t) Q x))
      (factor e u B * (r:ℝ)⁻¹ ^ #B)

theorem Shift.symm [Fintype V] [DecidableEq V] (h : Shift Q M e u E E') :
    Shift Q M e u E' E := by
  intro C hc h3
  simpa only [← mul_neg,neg_sub] using (h C hc h3).neg

/-- The polynomial whose exponential changes the corrected table. -/
def change (Q : V → Ω → ℝ) (E E' : (Ω → ℝ) → ℝ) : Family (Fin r) V :=
  (kept (fun n => n ≤ 3) E Q).add (kept (fun n => n ≤ 3) E' Q).neg

theorem Shift.exp [Fintype V] [DecidableEq V] (h : Shift Q M e u E E') (hu : 0 ≤ u)
    (B : Finset (Fin r)) :
    Major (fun t x => mask M B x * (change Q (E t) (E' t)).exp B x) (factor e u B) := by
  refine Major.exp M e hu (X := fun t => change Q (E t) (E' t)) (fun C hC => ?_) B
  by_cases hc : #C ≤ 3
  · simpa only [change,Family.add,Family.neg,kept,ite_eq_left hc,sub_eq_add_neg] using h C hC hc
  simp only [change,Family.add,Family.neg,kept,ite_eq_right hc,neg_zero,add_zero,mul_zero]
  exact Major.zero (mul_nonneg (factor_nonneg _ hu _) (by positivity))

theorem third_change (Q : V → Ω → ℝ) (E E' : (Ω → ℝ) → ℝ)
    (x : ↥B → V) (ω : Ω) :
    Tensor.third E' Q x ω = ∑ F ∈ B.powerset.attach,
      (change Q E E').exp F.val (split (mem_powerset.mp F.property) x).1 *
        Tensor.third E Q (split (mem_powerset.mp F.property) x).2 ω := by
  let Y (E : (Ω → ℝ) → ℝ) : Family (Fin r) V :=
    meanTable (fun n => n ≤ 3) E (fun F => F ω) Q
  have he (E) (D : Finset (Fin r)) (x : ↥D → V) : Tensor.third E Q x ω = Y E D x := by
    rw [Table.Partition.third_eq]
    rfl
  have h : Y E' = (Y E).mul (change Q E E').exp :=
    Table.Partition.meanTable_change _ _ _ _ _ (Table.Partition.linearOn_eval Q ω)
  rw [he,h,Family.mul,mul_comm,Table.Partition.Series.mul_apply,← sum_attach]
  refine sum_congr rfl fun F _ => ?_
  rw [Family.at_apply _ _ (mem_powerset.mp F.property),Family.at_apply _ _ sdiff_subset,he]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} {w : W → Ω → ℝ} {family : Finset W → Prop}
  {a : ℝ} {Q : ↥S → Ω → ℝ} {M : Fin r → ↥S → Prop}

theorem translate_term (hw : Weight μ w) (hd : D ⊆ B)
    (hc : Major (fun t x => mask M D x * (change Q (E t) (E' t)).exp D x) (factor e u D))
    (ht : Tube μ w family (fun t => table A L R p Q (E t) M (B \ D)) (a * factor e u (B \ D))) :
    Tube μ w family (fun t x ω => height A L R r p x * mask M B x *
      ((change Q (E t) (E' t)).exp D (split hd x).1 * Tensor.third (E t) Q (split hd x).2 ω))
        (a * factor e u B) := by
  let c (x : ↥B → ↥S) := height A L R r p x / height A L R r p (split hd x).2
  have hc' (x) : |c x| ≤ 1 := by
    rw [abs_of_pos (div_pos (height_pos _ _ _ _ _ _) (height_pos _ _ _ _ _ _))]
    exact (div_le_one (height_pos _ _ _ _ _ _)).mpr (height_split hd x)
  have k := (ht.prod hw hc).pull _ (split_injective hd) hc'
  rw [mul_left_comm,factor_split _ _ hd] at k
  convert k using 4 with t x ω
  dsimp only [table,c]
  rw [mask_split M hd x]
  have h₁ := (height_pos A L R r p (split hd x).2).ne'
  field_simp

/-- Change the center simultaneously in all the readings over a segment. -/
theorem translate (hw : Weight μ w) (hu : 0 ≤ u) (ha : 0 ≤ a) (hc : Shift Q M e u E E')
    (ht : ∀ B, Tube μ w family (fun t => table A L R p Q (E t) M B) (a * factor e u B))
    (B : Finset (Fin r)) :
    Tube μ w family (fun t => table A L R p Q (E' t) M B) (2^r * a * factor e u B) := by
  have h := Tube.sum hw B.powerset.attach (mul_nonneg ha (factor_nonneg e hu B))
    (Y := fun F t x ω => height A L R r p x * mask M B x *
      ((change Q (E t) (E' t)).exp F.val (split (mem_powerset.mp F.property) x).1 *
        Tensor.third (E t) Q (split (mem_powerset.mp F.property) x).2 ω)) fun F _ =>
      translate_term hw (mem_powerset.mp F.property) (hc.exp hu F.val) (ht _)
  have he : (fun t => table A L R p Q (E' t) M B) = fun t x ω =>
      ∑ F ∈ B.powerset.attach, height A L R r p x * mask M B x *
        ((change Q (E t) (E' t)).exp F.val (split (mem_powerset.mp F.property) x).1 *
          Tensor.third (E t) Q (split (mem_powerset.mp F.property) x).2 ω) := by
    funext t x ω
    rw [table,third_change Q (E t) (E' t),mul_sum]
  rw [he]
  refine h.mono ?_
  rw [card_attach,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ((card_le_univ B).trans_eq (Fintype.card_fin r))) ha)
    (factor_nonneg e hu B)

/-- Positions at the top order, indexed by the full subblock. -/
def lift (x : Fin r → ↥S) (a : ↥(univ : Finset (Fin r))) : ↥S := x a

theorem height_group {x : Fin r → ↥S} (hg : Group A R p x) :
    Real.sqrt (shape A L R x) ≤ height A L R r p (lift x) := by
  obtain ⟨a,ha⟩ := hg.2.2
  have hb : ((x a).val 0).toNat ≤ base A R r p := by
    rw [Int.toNat_le]
    exact_mod_cast ha.trans (Nat.le_ceil _)
  refine Real.sqrt_le_sqrt (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right ?_ R.cast_nonneg)))
  refine le_trans ?_ (Shape.costFrom_le (h := fun i => ((x i).val 0).toNat) ⟨a,hb⟩)
  exact sum_le_sum fun t _ => Shape.load_mono _ _
    (Shape.above_comp (h := fun i => ((x i).val 0).toNat)
      (Function.Embedding.subtype fun i => i ∈ (univ : Finset (Fin r))) t)


theorem Tube.scale {n : Type} [Fintype n] [DecidableEq n] {X : W → n → Ω → ℝ}
    (h : Tube μ w family X a) {d : ℝ} (hd : 0 ≤ d) :
    Tube μ w family (fun t i ω => d * X t i ω) (d*a) := by
  obtain ⟨ha,hX,C,hC,h₁,h₂⟩ := h
  refine ⟨mul_nonneg hd ha,fun t i => (Ladder.Walk.Tame.const _).mul (hX t i),
    d^2 • C,hC.smul (sq_nonneg _),?_,fun s hs => ?_⟩
  · rw [Schatten.norm_smul (by norm_num),abs_of_nonneg (sq_nonneg _),mul_pow]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have he (t) : moment μ (w t) (fun i ω => d * X t i ω) = d^2 • moment μ (w t) (X t) := by
    ext
    simp only [moment,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  simp only [he,← smul_sum]
  exact (h₂ s hs).smul (sq_nonneg _)

open scoped Classical in
/-- Final restriction to the group and the original shape weight. -/
theorem restrict_group {N : ℕ+} {μ : Measure (SpinConfiguration N)}
    {w : W → SpinConfiguration N → ℝ}
    {Q : ↥S → SpinConfiguration N → ℝ} {E : W → (SpinConfiguration N → ℝ) → ℝ} {I : Set ↥S}
    (h : Tube μ w family (fun t => table A L R p Q (E t) (slots A R p e I) univ) a)
    {v : ℝ} (hv : 0 ≤ v) :
    Tube μ w family (fun t => groupTable A L R v p Q (E t) e I)
      ((Real.sqrt (r.factorial) * v^r)⁻¹ * a) := by
  let Y := {x : Fin r → ↥S // Group A R p x ∧ x e ∈ I}
  let f (x : Y) := Real.sqrt (shape A L R x.val) / height A L R r p (lift x.val)
  have hf (x : Y) : |f x| ≤ 1 := by
    have hp := height_pos A L R r p (lift x.val)
    unfold f
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le),div_le_one hp]
    exact height_group x.property.1
  have h₁ : Function.Injective (fun x : Y => lift x.val) := by
    intro x y hxy
    exact Subtype.ext (funext fun i => congrFun hxy ⟨i,mem_univ _⟩)
  have h₂ := (h.pull _ h₁ hf).scale
    (show 0 ≤ (Real.sqrt (r.factorial) * v^r)⁻¹ by positivity)
  have h₃ (x : Y) : mask (slots A R p e I) univ (lift x.val) = 1 := by
    unfold mask
    refine ite_eq_left fun i => ⟨x.property.1.1 i.val,fun hr => x.property.1.2.1 hr i.val,?_⟩
    intro hi
    rw [lift,hi]
    exact x.property.2
  have h₄ (t) (x : Y) : Tensor.third (E t) Q (lift x.val) = Tensor.third (E t) Q x.val := by
    rw [Table.Partition.third_eq,Table.Partition.third_eq]
    exact Table.Partition.removed_equiv _ _ _ (Equiv.subtypeUnivEquiv mem_univ) _
  convert h₂ using 4 with t x σ
  rw [groupTable,table,h₃,h₄]
  unfold f
  have hh := (height_pos A L R r p (lift x.val)).ne'
  rw [mul_one,← mul_assoc (Real.sqrt _ / _),div_mul_cancel₀ _ hh,div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
