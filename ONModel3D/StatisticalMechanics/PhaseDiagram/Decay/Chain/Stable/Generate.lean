module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Absorb

/-! The generating polynomial of labels close to the points of a word, items 8 and 9 of
decay-vanish.md, section four. A column consists of labels close to one point. In the double
limit it acts on the content of this point through its first two elementary symmetric functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Asymptotics
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- The mean of the word `T` times `1 + a z` for the coefficients and labels of a list. -/
def gen {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) :
    List (ℂ × Cell) → List Cell → ℝ × ℕ → ℂ
  | [],T,q => (reading i j ν L T q : ℂ)
  | p :: S,T,q => gen i j ν L S T q + p.1 * gen i j ν L S (p.2 :: T) q

/-- The labels of a generating polynomial. -/
def cells (S : List (ℂ × Cell)) : List Cell := S.map Prod.snd

/-- Labels close to the point `c`, given by coefficients, ranks and signs. -/
def column (c : Space) (K : List (ℂ × ℕ × Bool)) : List (ℂ × Cell) :=
  K.map fun p => (p.1,⟨c,p.2.1,.single p.2.2⟩)

/-- The sum of the coefficients of one sign. -/
def linear (s : Bool) (K : List (ℂ × ℕ × Bool)) : ℂ :=
  (K.map fun p => if p.2.2 = s then p.1 else 0).sum

/-- The sum of the products of two coefficients of one sign. -/
def square (s : Bool) : List (ℂ × ℕ × Bool) → ℂ
  | [] => 0
  | p :: K => square s K + (if p.2.2 = s then p.1 else 0) * linear s K

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {L : ℕ}
  {T T' : List Cell} {S : List (ℂ × Cell)} {K : List (ℂ × ℕ × Bool)} {x y : Cell} {s t : Bool}
  {c : Space}

theorem gen_perm (h : T.Perm T') : gen i j ν L S T = gen i j ν L S T' := by
  induction S generalizing T T' with
  | nil =>
    funext q
    rw [gen,gen,reading_perm h]
  | cons p S ih =>
    funext q
    rw [gen,gen,ih h,ih (h.cons _)]

theorem perm_cells (S : List (ℂ × Cell)) (x : Cell) (T : List Cell) :
    (x :: (cells S ++ T)).Perm (cells S ++ x :: T) := List.perm_middle.symm

theorem const_tame (c : ℂ) : Tame fun _ : ℝ × ℕ => c := Tame.of_small tendsto_const_nhds

theorem Tame.ofReal {f : ℝ × ℕ → ℝ} (h : Tame f) : Tame fun q => (f q : ℂ) := by
  have h1 := IsBigO.norm_left h
  exact IsBigO.of_norm_left (h1.congr_left fun q => (Complex.norm_real _).symm)

theorem small_ofReal {f : ℝ × ℕ → ℝ} (h : Tendsto f near (𝓝 0)) :
    Tendsto (fun q => (f q : ℂ)) near (𝓝 0) := by
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp h
  rw [Complex.ofReal_zero] at h1
  exact h1

/-- The hypotheses under which the double limits are computed. -/
structure Rule {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  expansion : Expansion i j ν
  null : Null i j ν
  constant : Constant i j ν
  positive : Positive i j ν
  bounded : Bounded i j ν

variable (H : Rule i j ν)

include H in
theorem gen_tame (h : Good L (cells S ++ T)) : Tame (gen i j ν L S T) := by
  induction S generalizing T with
  | nil =>
    exact (reading_tame H.expansion H.null H.constant H.positive H.bounded h).ofReal
  | cons p S ih =>
    exact (ih h.tail).add ((const_tame p.1).mul (ih (h.perm (perm_cells S p.2 T))))

include H in
/-- A label is taken at its base point. -/
theorem gen_absorb (h : Good L (cells S ++ x :: y :: T)) (hx : x.rank ≠ 0)
    (hs : x.kind = .single s) (hy : y.rank = 0) (hxy : x.base = y.base) :
    Tendsto (fun q => gen i j ν L S (x :: y :: T) q -
      (y.kind.factor (coefficient i j ν q.2) s : ℂ) * gen i j ν L S (y.rest s ++ T) q)
        near (𝓝 0) := by
  induction S generalizing T with
  | nil =>
    refine (small_ofReal (absorb H.expansion H.null H.constant H.positive H.bounded h hx hs hy
      hxy)).congr fun q => ?_
    simp only [gen]
    push_cast
    ring
  | cons p S ih =>
    have h1 := h.perm (perm_cells S p.2 _)
    have h2 : (p.2 :: x :: y :: T).Perm (x :: y :: p.2 :: T) :=
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    have h3 := ih (T := p.2 :: T) (h1.perm (h2.append_left _))
    have h4 := (ih h.tail).add ((h3.const_mul p.1).trans_eq (by rw [mul_zero]))
    rw [add_zero] at h4
    refine h4.congr fun q => ?_
    rw [gen,gen,gen_perm h2,gen_perm (List.perm_middle (l₁ := y.rest s) (a := p.2) (l₂ := T))]
    ring

include H in
/-- A label without base point is small. -/
theorem gen_none (h : Good L (cells S ++ x :: T)) (hx : x.rank ≠ 0) (hS : ∀ p ∈ S, p.2.rank ≠ 0)
    (h0 : ∀ y ∈ T, y.rank = 0 → y.base ≠ x.base) :
    Tendsto (gen i j ν L S (x :: T)) near (𝓝 0) := by
  induction S generalizing T with
  | nil =>
    exact small_ofReal (absorb_none H.expansion H.null H.constant H.positive H.bounded h hx h0)
  | cons p S ih =>
    have hS' : ∀ p ∈ S, p.2.rank ≠ 0 := fun q hq => hS q (List.mem_cons_of_mem _ hq)
    have h1 := h.perm (perm_cells S p.2 _)
    have h3 := ih (T := p.2 :: T) (h1.perm ((List.Perm.swap _ _ _).append_left _)) hS'
      fun y hy hr => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hr (hS p List.mem_cons_self)
        · exact h0 y hy hr
    have h4 := (ih h.tail hS' h0).add ((h3.const_mul p.1).trans_eq (by rw [mul_zero]))
    rw [add_zero] at h4
    refine h4.congr fun q => ?_
    rw [gen,gen_perm (List.Perm.swap _ _ _)]

theorem column_cons (c : Space) (p : ℂ × ℕ × Bool) (K : List (ℂ × ℕ × Bool)) (S : List (ℂ × Cell)) :
    column c (p :: K) ++ S = (p.1,⟨c,p.2.1,.single p.2.2⟩) :: (column c K ++ S) := rfl

theorem linear_cons (s : Bool) (p : ℂ × ℕ × Bool) (K : List (ℂ × ℕ × Bool)) :
    linear s (p :: K) = (if p.2.2 = s then p.1 else 0) + linear s K := by simp [linear]

include H in
/-- A column without base point. -/
theorem column_none (h : Good L (cells (column c K ++ S) ++ T)) (hK : ∀ p ∈ K, p.2.1 ≠ 0)
    (hS : ∀ p ∈ S, p.2.rank ≠ 0) (h0 : ∀ y ∈ T, y.rank = 0 → y.base ≠ c) :
    Tendsto (fun q => gen i j ν L (column c K ++ S) T q - gen i j ν L S T q) near (𝓝 0) := by
  induction K with
  | nil => simp [column]
  | cons p K ih =>
    rw [column_cons] at h ⊢
    have hK' : ∀ p ∈ K, p.2.1 ≠ 0 := fun q hq => hK q (List.mem_cons_of_mem _ hq)
    have hr : ∀ p ∈ column c K ++ S, p.2.rank ≠ 0 := fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
        exact hK' p hp
      · exact hS q hq
    have h1 := gen_none H (h.perm (perm_cells _ _ T)) (hK p List.mem_cons_self) hr h0
    have h4 := (ih h.tail hK').add ((h1.const_mul p.1).trans_eq (by rw [mul_zero]))
    rw [add_zero] at h4
    refine h4.congr fun q => ?_
    rw [gen]
    ring

theorem Good.other (h : Good L (y :: T)) (hy : y.rank = 0) :
    ∀ z ∈ T, z.rank = 0 → z.base ≠ y.base := fun z hz hr =>
  ((List.pairwise_cons.mp h.apart).1 z hz (hy.trans hr.symm)).2.symm

theorem Good.right {A : List Cell} (h : Good L (A ++ T)) : Good L T :=
  h.sub (List.sublist_append_right _ _)

theorem Good.drop {A : List Cell} (h : Good L (A ++ y :: T)) : Good L (A ++ T) :=
  h.sub ((List.sublist_cons_self _ _).append_left _)

include H in
/-- A column at a residue. -/
theorem column_residue {s' : Bool} (h : Good L (cells (column c K ++ S) ++ ⟨c,0,.residue s' t⟩ :: T))
    (hK : ∀ p ∈ K, p.2.1 ≠ 0) (hS : ∀ p ∈ S, p.2.rank ≠ 0) :
    Tendsto (fun q => gen i j ν L (column c K ++ S) (⟨c,0,.residue s' t⟩ :: T) q -
      (gen i j ν L S (⟨c,0,.residue s' t⟩ :: T) q +
        (if s' = !t then 2 * (coefficient i j ν q.2 : ℂ) else 0) * linear (!t) K *
          gen i j ν L S T q)) near (𝓝 0) := by
  induction K with
  | nil => simp [column,linear]
  | cons p K ih =>
    rw [column_cons] at h ⊢
    have hK' : ∀ p ∈ K, p.2.1 ≠ 0 := fun q hq => hK q (List.mem_cons_of_mem _ hq)
    have h1 := gen_absorb H (h.perm (perm_cells _ _ _)) (hK p List.mem_cons_self) rfl rfl rfl
    have h2 := column_none H h.tail.drop hK' hS (h.tail.right.other rfl)
    have h3 := mul_small ((factor_tame H.positive p.2.2 (.residue s' t)).ofReal) h2
    have h4 := (ih h.tail hK').add (((h1.add h3).const_mul p.1).trans_eq (by rw [add_zero,mul_zero]))
    rw [add_zero] at h4
    refine h4.congr fun q => ?_
    rw [gen,linear_cons]
    simp only [Cell.rest,Kind.rest,List.map_nil,List.nil_append,Kind.factor]
    by_cases h5 : s' = !t <;> by_cases h6 : p.2.2 = !t <;> simp [h5,h6] <;> ring

include H in
/-- A column at an ordinary label. -/
theorem column_single (h : Good L (cells (column c K ++ S) ++ ⟨c,0,.single t⟩ :: T))
    (hK : ∀ p ∈ K, p.2.1 ≠ 0) (hS : ∀ p ∈ S, p.2.rank ≠ 0) :
    Tendsto (fun q => gen i j ν L (column c K ++ S) (⟨c,0,.single t⟩ :: T) q -
      (gen i j ν L S (⟨c,0,.single t⟩ :: T) q + linear (!t) K * gen i j ν L S T q))
        near (𝓝 0) := by
  induction K with
  | nil => simp [column,linear]
  | cons p K ih =>
    rw [column_cons] at h ⊢
    have hK' : ∀ p ∈ K, p.2.1 ≠ 0 := fun q hq => hK q (List.mem_cons_of_mem _ hq)
    have h1 := gen_absorb H (h.perm (perm_cells _ _ _)) (hK p List.mem_cons_self) rfl rfl rfl
    have h2 := column_none H h.tail.drop hK' hS (h.tail.right.other rfl)
    have h3 := mul_small ((factor_tame H.positive p.2.2 (.single t)).ofReal) h2
    have h4 := (ih h.tail hK').add (((h1.add h3).const_mul p.1).trans_eq (by rw [add_zero,mul_zero]))
    rw [add_zero] at h4
    refine h4.congr fun q => ?_
    rw [gen,linear_cons]
    simp only [Cell.rest,Kind.rest,List.map_nil,List.nil_append,Kind.factor]
    by_cases h6 : p.2.2 = !t <;> simp [h6] <;> ring

include H in
/-- A column at a double label. -/
theorem column_double (h : Good L (cells (column c K ++ S) ++ ⟨c,0,.double t⟩ :: T))
    (hK : ∀ p ∈ K, p.2.1 ≠ 0) (hS : ∀ p ∈ S, p.2.rank ≠ 0) :
    Tendsto (fun q => gen i j ν L (column c K ++ S) (⟨c,0,.double t⟩ :: T) q -
      (gen i j ν L S (⟨c,0,.double t⟩ :: T) q +
        linear (!t) K * gen i j ν L S (⟨c,0,.residue (!t) t⟩ :: T) q +
        linear t K * gen i j ν L S (⟨c,0,.residue t t⟩ :: T) q +
        2 * (coefficient i j ν q.2 : ℂ) * square (!t) K * gen i j ν L S T q)) near (𝓝 0) := by
  induction K with
  | nil => simp [column,linear,square]
  | cons p K ih =>
    rw [column_cons] at h ⊢
    have hK' : ∀ p ∈ K, p.2.1 ≠ 0 := fun q hq => hK q (List.mem_cons_of_mem _ hq)
    have h1 := gen_absorb H (h.perm (perm_cells _ _ _)) (hK p List.mem_cons_self) rfl rfl rfl
    have h7 : Good L (cells (column c K ++ S) ++ ⟨c,0,.residue p.2.2 t⟩ :: T) :=
      ((h.tail.perm (perm_cells _ _ _).symm).change rfl _).perm (perm_cells _ _ _)
    have h2 := column_residue H h7 hK' hS
    have h4 := (ih h.tail hK').add (((h1.add h2).const_mul p.1).trans_eq (by rw [add_zero,mul_zero]))
    rw [add_zero] at h4
    refine h4.congr fun q => ?_
    rw [gen,linear_cons,linear_cons,square]
    simp only [Cell.rest,Kind.rest,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      Kind.factor]
    rcases Bool.eq_or_eq_not p.2.2 t with h6 | h6 <;> simp [h6] <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
