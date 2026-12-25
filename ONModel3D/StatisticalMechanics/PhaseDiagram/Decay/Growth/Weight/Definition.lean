module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Legs of the exchange of large-charge/tensorhardy.md. A double centre `i` carries
the fixed legs `fix i` and auxiliary legs `aux i`, all other labels are `free o`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

universe u v

inductive Leg (I : Type u) (O : Type v)
  | fix (i : I) | aux (i : I) | free (o : O)
  deriving DecidableEq

variable {I : Type u} {O : Type v}

def centre : Leg I O → I ⊕ O
  | .fix i => .inl i
  | .aux i => .inl i
  | .free o => .inr o

/-- The factor of a leg which leaves its centre. -/
def price (D : I → ℝ) (w : O → ℝ) : Leg I O → ℝ
  | .fix i => D i
  | .aux i => D i
  | .free o => w o

variable [DecidableEq I] [DecidableEq O]

/-- The factor of a partner of the double label at `i`. -/
def near (A D : I → ℝ) (w : O → ℝ) (i : I) : Leg I O → ℝ
  | .aux k => if k = i then √(A i) else D k
  | .fix k => D k
  | .free o => w o

/-- The input of the recursion for means `F` of tables of at most `n` legs. The common
background and the second table of an exchange only contain legs of double centres. -/
structure Weighted (F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ)
    (A D B : I → ℝ) (w : O → ℝ) (n : ℕ) (K L : ℝ) : Prop where
  pos : ∀ i, 0 < A i ∧ 0 < D i ∧ 0 ≤ B i
  ordinary : ∀ o, 0 ≤ w o
  nonneg : ∀ P M, 0 ≤ F P M
  flip : ∀ P M, F P M = F M P
  empty : F 0 0 = 1
  neutral : ∀ P M, P.card ≠ M.card → F P M = 0
  exchange : ∀ G E P M P' M' : Multiset (Leg I O),
    (G+E+G+E+P+M+P'+M').card ≤ n → (∀ o, .free o ∉ G+E+P'+M') → ∀ x ∈ P,
    F (G+P) (E+M) * F (G+P') (E+M') ≤
      K * ((M.map fun y => F (G+P.erase x) (E+M.erase y) * F (G+x::ₘP') (E+y::ₘM')).sum +
        (P'.map fun y => F (G+y::ₘP.erase x) (E+M) * F (G+x::ₘP'.erase y) (E+M')).sum)
  pair : ∀ i P M, (.fix i::ₘ.fix i::ₘP+M).card ≤ n →
    F (.fix i::ₘ.fix i::ₘP) M ≤
      K * (M.map fun y => ((M.erase y).map fun v =>
        F {.fix i,.fix i} {y,v} * F P ((M.erase y).erase v)).sum).sum
  dipole : ∀ i, F {.fix i} {.aux i} = A i
  cross : ∀ a b, centre a ≠ centre b → F {a} {b} ≤ price D w a * price D w b
  small : ∀ i, L * D i ^ 2 ≤ A i
  triple : ∀ i a b, a ≠ .fix i → b ≠ .fix i →
    F {.fix i,.fix i} {a,b} ≤ K * B i * near A D w i a * near A D w i b
  mirror : ∀ i k, i ≠ k → F {.fix i,.fix i,.aux k} {.aux i,.fix k,.fix k} ≤
    K * (B i * B k * √(A i * A k))

variable {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n m : ℕ} {K L K' L' : ℝ}

theorem Weighted.near_nonneg (h : Weighted F A D B w n K L) (i : I) (a : Leg I O) :
    0 ≤ near A D w i a := by
  cases a with
  | fix k => exact (h.pos k).2.1.le
  | aux k =>
    rw [near]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact (h.pos k).2.1.le
  | free o => exact h.ordinary o

theorem Weighted.relax (h : Weighted F A D B w n K L) (hn : m ≤ n) (hK : K ≤ K')
    (hL : L' ≤ L) : Weighted F A D B w m K' L' where
  pos := h.pos
  ordinary := h.ordinary
  nonneg := h.nonneg
  flip := h.flip
  empty := h.empty
  neutral := h.neutral
  exchange G E P M P' M' hc hf x hx := by
    refine (h.exchange G E P M P' M' (hc.trans hn) hf x hx).trans
      (mul_le_mul_of_nonneg_right hK (add_nonneg ?_ ?_))
    all_goals
      refine Multiset.sum_nonneg fun a ha => ?_
      obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp ha
      exact mul_nonneg (h.nonneg _ _) (h.nonneg _ _)
  pair i P M hc := by
    refine (h.pair i P M (hc.trans hn)).trans
      (mul_le_mul_of_nonneg_right hK (Multiset.sum_nonneg fun a ha => ?_))
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp ha
    refine Multiset.sum_nonneg fun a ha => ?_
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp ha
    exact mul_nonneg (h.nonneg _ _) (h.nonneg _ _)
  dipole := h.dipole
  cross := h.cross
  small i := (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans (h.small i)
  triple i a b ha hb := (h.triple i a b ha hb).trans (by
    have := (h.pos i).2.2
    have := h.near_nonneg i a
    have := h.near_nonneg i b
    gcongr)
  mirror i k hk := (h.mirror i k hk).trans (by
    have := (h.pos i).2.2
    have := (h.pos k).2.2
    gcongr)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
