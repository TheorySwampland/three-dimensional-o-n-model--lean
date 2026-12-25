module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Operator

/-! The two finite variations on the rectangles of one layer, slow/far.md (3), the
rectangular truncation of both kinds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel top)

variable {R C J Λ Λ' : Type} [Fintype R] [Fintype C] [Fintype J] [Fintype Λ] [Fintype Λ']
  [DecidableEq R] [DecidableEq C]


/-- The matrices with the factors `U` and `V` at the times of the rows. -/
def timed {T : Type} [Fintype T] (time : T → ℕ) (U : Matrix T R ℝ) (V : Matrix T C ℝ) (j : ℕ) :
    Matrix R C ℝ := ∑ i, if time i = j then vecMulVec (U i) (V i) else 0

/-- The local decomposition of a variation on a set of times, each term with one factor in the
operator norm. -/
def Splits (K : ℕ) (G : ℕ → Matrix R C ℝ) (P : ℕ → Prop) (c : ℝ) : Prop :=
  ∃ (q : ℕ) (T : Fin q → Type) (_ : ∀ a, Fintype (T a)) (time : ∀ a, T a → ℕ)
    (U : ∀ a, Matrix (T a) R ℝ) (V : ∀ a, Matrix (T a) C ℝ),
    (∀ a i, time a i < K) ∧ (∀ j, P j → G j = ∑ a, timed (time a) (U a) (V a) j) ∧
      ∑ a, min (top (U a) * Schatten.norm 4 (V a)) (Schatten.norm 4 (U a) * top (V a)) ≤ c

/-- The decomposition of the deduction on a set of times. -/
def Factors (K : ℕ) (G : ℕ → Matrix R C ℝ) (P : ℕ → Prop) (c : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (time : T → ℕ) (U : Matrix T R ℝ) (V : Matrix T C ℝ),
    (∀ i, time i < K) ∧ (∀ j, P j → G j = timed time U V j) ∧
      Schatten.norm 7 U * Schatten.norm 8 V ≤ c

variable {A : ℕ → Matrix R R ℝ} {β b r Z : ℝ} {lab : ℕ → Λ × Λ'} {X : Matrix C J ℝ} {lo hi : J → ℕ}
  {K L u : ℕ} {G G' : ℕ → Matrix R C ℝ}

omit [Fintype J] [Fintype Λ] [Fintype Λ'] [DecidableEq C] in
theorem part_congr (B : Λ) (h : ∀ j < u, (lab j).1 = B → ¬ Stop lab j → G j = G' j) (l : J) (μ : Λ')
    (ρ : R) : part A β lab X lo hi u G (l,(B,μ),ρ) = part A β lab X lo hi u G' (l,(B,μ),ρ) := by
  refine sum_congr rfl fun j hj => ?_
  by_cases h1 : (lo l ≤ j ∧ j < hi l) ∧ lab j = (B,μ) ∧ ¬ Stop lab j
  · rw [ite_eq_left h1, ite_eq_left h1, h j (mem_range.mp hj) (by rw [h1.2.1]) h1.2.2]
  · rw [ite_eq_right h1, ite_eq_right h1]

omit [Fintype J] [Fintype Λ] [Fintype Λ'] [DecidableEq C] in
theorem part_sum {ι : Type} (s : Finset ι) (H : ι → ℕ → Matrix R C ℝ) (p : J × (Λ × Λ') × R) :
    part A β lab X lo hi u (fun j => ∑ a ∈ s, H a j) p =
      ∑ a ∈ s, part A β lab X lo hi u (H a) p := by
  simp only [part]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [sum_mulVec, mulVec_sum, Finset.sum_apply]
  · simp

/-- The rows of the segment `B`. -/
def Usable (lab : ℕ → Λ × Λ') (u : ℕ) (B : Λ) (j : ℕ) : Prop :=
  (lab j).1 = B ∧ ¬ Stop lab j ∧ j < u

omit [Fintype J] [Fintype Λ] [Fintype Λ'] [DecidableEq C] in
theorem part_timed {T : Type} [Fintype T] (time : T → ℕ) (U : Matrix T R ℝ) (V : Matrix T C ℝ)
    (B : Λ) (l : J) (μ : Λ') (ρ : R) : part A β lab X lo hi u (timed time U V) (l,(B,μ),ρ) =
      ((gated A β time U)ᵀ * cutoff (fun i => Usable lab u B (time i)) (fun i => (lab (time i)).2)
        time lo hi X V) ρ (l,μ) := by
  classical
  have h1 (j : ℕ) : (gate A β j *ᵥ (timed time U V j *ᵥ X.col l)) ρ =
      ∑ i, if time i = j then (gate A β j *ᵥ U i) ρ * (V * X) i l else 0 := by
    rw [timed, sum_mulVec, mulVec_sum, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [vecMulVec_mulVec]
      have : MulOpposite.op (V i ⬝ᵥ X.col l) • U i = ((V * X) i l) • U i := by
        ext; simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        rw [mul_comm]; rfl
      rw [this, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp
  rw [part, Matrix.mul_apply]
  simp only [h1]
  have h2 (j : ℕ) : (if (lo l ≤ j ∧ j < hi l) ∧ lab j = (B,μ) ∧ ¬ Stop lab j then
      ∑ i, (if time i = j then (gate A β j *ᵥ U i) ρ * (V * X) i l else 0) else 0) =
      ∑ i, if time i = j ∧ (lo l ≤ j ∧ j < hi l) ∧ lab j = (B,μ) ∧ ¬ Stop lab j then
        (gate A β j *ᵥ U i) ρ * (V * X) i l else 0 := by
    split_ifs with h
    · exact sum_congr rfl fun i _ => by simp [h]
    · exact (sum_eq_zero fun i _ => ite_eq_right fun h' => h h'.2).symm
  simp only [h2]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change _ = (gate A β (time i) *ᵥ U i) ρ * (if Usable lab u B (time i) ∧ (lab (time i)).2 = μ ∧
    lo l ≤ time i ∧ time i < hi l then (V * X) i l else 0)
  by_cases h : Usable lab u B (time i) ∧ (lab (time i)).2 = μ ∧ lo l ≤ time i ∧ time i < hi l
  · rw [ite_eq_left h, sum_eq_single (time i)]
    · exact ite_eq_left ⟨rfl, h.2.2, Prod.ext h.1.1 h.2.1, h.1.2.1⟩
    · intro j _ hj; exact ite_eq_right fun h' => hj h'.1.symm
    · intro h'; exact absurd (mem_range.mpr h.1.2.2) h'
  · rw [ite_eq_right h, mul_zero]
    refine sum_eq_zero fun j hj => ite_eq_right fun h' => h ?_
    obtain ⟨rfl,h1,h3,h4⟩ := h'
    exact ⟨⟨by rw [h3], h4, mem_range.mp hj⟩, by rw [h3], h1⟩

omit [Fintype Λ] [DecidableEq C] in
theorem sum_part_timed {T : Type} [Fintype T] (time : T → ℕ) (U : Matrix T R ℝ) (V : Matrix T C ℝ)
    (B : Λ) : ∑ q : J × Λ' × R, part A β lab X lo hi u (timed time U V) (q.1,(B,q.2.1),q.2.2) ^ 2 =
      total ((gated A β time U)ᵀ * cutoff (fun i => Usable lab u B (time i))
        (fun i => (lab (time i)).2) time lo hi X V) := by
  rw [← total_transpose, total, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun μ _ => sum_congr rfl fun ρ _ => by rw [part_timed]; rfl

omit [DecidableEq R] [DecidableEq C] [Fintype J] [Fintype C] in
theorem Removal.mono {T : Type} [Fintype T] {f : Matrix T R ℝ → Matrix T R ℝ} {κ κ' : ℝ}
    (h : Removal f κ) (hκ : κ ≤ κ') : Removal f κ' :=
  ⟨h.add, fun U B hB hU => (h.op U B hB hU).mono (mul_le_mul_of_nonneg_right hκ hB), h.total_le⟩

omit [DecidableEq C] in
theorem Restriction.mono {T P : Type} [Fintype T] [Fintype P] {g : Matrix T C ℝ → Matrix T P ℝ}
    {κ κ' : ℝ} (h : Restriction g X κ) (hκ : κ ≤ κ') : Restriction g X κ' :=
  ⟨h.add, fun V B hB hV => (h.op V B hB hV).mono (mul_le_mul_of_nonneg_right hκ hB), h.total_le⟩

/-- The common assumptions on the removal and on the family of one layer. -/
structure Layered (A : ℕ → Matrix R R ℝ) (β : ℝ) (X : Matrix C J ℝ) (lo hi : J → ℕ) (K L : ℕ)
    (b r Z : ℝ) : Prop where
  symm : ∀ j, (A j)ᵀ = A j
  pos : 0 < β
  losses_lt : #(losses A β K) < 2^L
  le : ∀ l, lo l ≤ hi l
  nonneg : 0 ≤ b
  op : Op X b
  columns : ∃ J₀ : Finset J, (∀ c, ∀ l ∉ J₀, X c l = 0) ∧ #J₀ < 2^L
  one_le : 1 ≤ r
  total_le : total X ≤ r
  one_le' : 1 ≤ Z
  removal_le : 2 * (1 + L^2) ≤ Z
  cut_le : 4 * L^2 * b ≤ Z
  op_le : b ≤ Z

omit [Fintype Λ] [DecidableEq C] in
theorem Layered.pair (h : Layered A β X lo hi K L b r Z) {T : Type} [Fintype T] {time : T → ℕ}
    (ht : ∀ i, time i < K) (B : Λ) : Removal (gated A β time) Z ∧
      Restriction (cutoff (fun i => Usable lab u B (time i)) (fun i => (lab (time i)).2)
        time lo hi X) X Z ∧ Op Xᵀ Z := by
  obtain ⟨J₀,h0,hJ⟩ := h.columns
  exact ⟨(gated_removal h.symm h.pos (fun i => (ht i).le) h.losses_lt).mono h.removal_le,
    (cutoff_restriction _ _ time h.le h.nonneg h.op h0 hJ).mono h.cut_le,
    (h.op.transpose h.nonneg).mono h.op_le⟩

omit [DecidableEq R] in
theorem sum_segment (f : J × (Λ × Λ') × R → ℝ) :
    ∑ p, f p = ∑ B, ∑ q : J × Λ' × R, f (q.1,(B,q.2.1),q.2.2) := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

/-- The local variation. -/
theorem splits_le (h : Layered A β X lo hi K L b r Z) (hu : u ≤ K) {c : Λ → ℝ}
    (hG : ∀ B, Splits K G (fun j => j < K ∧ (lab j).1 = B ∧ ¬ Stop lab j) (c B)) :
    ∑ p, part A β lab X lo hi u G p ^ 2 ≤ 4 * Z^2 * √r * ∑ B, c B ^ 2 := by
  classical
  rw [sum_segment, mul_sum]
  refine sum_le_sum fun B _ => ?_
  obtain ⟨q,T,_,time,U,V,ht,hG,hc⟩ := hG B
  let d : Fin q → ℝ := fun a =>
    min (top (U a) * Schatten.norm 4 (V a)) (Schatten.norm 4 (U a) * top (V a))
  have hd (a) : 0 ≤ d a := le_min (mul_nonneg (top_nonneg _) (Schatten.norm_nonneg _ _))
    (mul_nonneg (Schatten.norm_nonneg _ _) (top_nonneg _))
  have hZ := h.one_le'
  have h1 (a : Fin q) : ∑ p : J × Λ' × R, part A β lab X lo hi u (timed (time a) (U a) (V a))
      (p.1,(B,p.2.1),p.2.2) ^ 2 ≤ (2 * Z * √√r * d a)^2 := by
    obtain ⟨h2,h3,h4⟩ := h.pair (lab := lab) (u := u) (ht a) B
    rw [sum_part_timed]
    have h5 : (2 * Z * √√r * d a)^2 = 4 * Z^2 * √r * d a ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg r)]; ring
    rw [h5]
    obtain h6 | h6 := min_choice (top (U a) * Schatten.norm 4 (V a))
      (Schatten.norm 4 (U a) * top (V a))
    · simp only [d, h6]
      exact total_top_four h2 h3 hZ h.one_le h.total_le h4 (U a) (V a)
    · simp only [d, h6]
      exact total_four_top h2 h3 hZ h.one_le h.total_le (U a) (V a)
  have h2 (p : J × Λ' × R) : part A β lab X lo hi u G (p.1,(B,p.2.1),p.2.2) =
      ∑ a, part A β lab X lo hi u (timed (time a) (U a) (V a)) (p.1,(B,p.2.1),p.2.2) := by
    rw [← part_sum]
    exact part_congr B (fun j hj h1 h3 => hG j ⟨hj.trans_le hu, h1, h3⟩) _ _ _
  simp only [h2]
  refine (sum_sq_sum_le univ (fun a _ => mul_nonneg (by positivity) (hd a)) fun a _ => h1 a).trans ?_
  rw [← mul_sum, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg r)]
  have h3 : (∑ a, d a)^2 ≤ c B ^ 2 := pow_le_pow_left₀ (sum_nonneg fun a _ => hd a) hc 2
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Z^2 * √r by positivity)
  linarith

/-- The deduction with many directions. -/
theorem factors_le (h : Layered A β X lo hi K L b r Z) (hu : u ≤ K) {c : ℝ}
    (hG : Factors K G (fun j => j < K) c) : ∑ p, part A β lab X lo hi u G p ^ 2 ≤
      Fintype.card Λ * (16 * Z^2 * r^(99/200:ℝ) * c^2) := by
  classical
  obtain ⟨T,_,time,U,V,ht,hG,hc⟩ := hG
  have hZ := h.one_le'
  have hr := h.one_le
  rw [sum_segment]
  refine (sum_le_sum fun B _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
  obtain ⟨h2,h3,h4⟩ := h.pair (lab := lab) (u := u) ht B
  have h5 (p : J × Λ' × R) : part A β lab X lo hi u G (p.1,(B,p.2.1),p.2.2) =
      part A β lab X lo hi u (timed time U V) (p.1,(B,p.2.1),p.2.2) :=
    part_congr B (fun j hj _ _ => hG j (hj.trans_le hu)) _ _ _
  simp only [h5]
  rw [sum_part_timed]
  refine (total_seven_eight h2 h3 hZ h.one_le h.total_le h4 U V).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Schatten.norm_nonneg _ _)
    (Schatten.norm_nonneg _ _)) hc 2) ?_
  have := Real.rpow_nonneg (zero_le_one.trans hr) (99/200)
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
