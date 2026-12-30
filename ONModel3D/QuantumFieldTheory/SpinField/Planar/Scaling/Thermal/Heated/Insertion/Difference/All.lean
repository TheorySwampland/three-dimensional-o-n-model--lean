module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Step

/-! Differences of a bond along several lattice vectors, tested by one linear
reading. A long step is a sum of unit steps along the axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

/-- Every multi-index, axis by axis. -/
theorem decays (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    {k₁ T : ℝ} {k₀ : ℕ} (hk : 0 < k₁) (hf : Dose.Transport.Flow ν k₀ k₁) (hT : 0 ≤ T)
    (α : Fin 3 → ℕ) : Decays ν T α := by
  have h₀ : Decays ν T 0 := by
    obtain ⟨N,hN,h⟩ := bond_frozen hν hp hb hk hf hT
    refine ⟨N,hN,1,le_rfl,fun n hn t ht μ hμ d L hL => ?_⟩
    have := h n hn t ht μ hμ d L hL
    simpa [order,several_zero] using this
  have h₂ (α : Fin 3 → ℕ) (h : α 0 = 0) (h' : α 1 = 0) : Decays ν T α := by
    refine h₀.axis hν hp hb 2 α ?_
    have he : Function.update α 2 0 + Function.update α 2 0 = 0 := by
      funext i
      fin_cases i <;> simp [h,h']
    rwa [he]
  have h₁ (α : Fin 3 → ℕ) (h : α 0 = 0) : Decays ν T α :=
    h₀.axis hν hp hb 1 α (h₂ _ (by simp [h]) (by simp))
  exact h₀.axis hν hp hb 0 α (h₁ _ (by simp))

/-- The difference along a lattice vector. -/
def along (w : Site) (X : Observable) : Observable := move w X - X

/-- Differences along a list of vectors, the last one applied first. -/
def chain : List Site → Observable → Observable
  | [],X => X
  | w::l,X => along w (chain l X)

/-- The length of a vector in unit steps. -/
def path (w : Site) : ℕ := (w 0).natAbs + (w 1).natAbs + (w 2).natAbs

/-- A linear reading of an observable at a base point. -/
structure Reading (J : Observable → Site → ℝ) : Prop where
  sub : ∀ X Y b, Continuous X → Continuous Y → J (X - Y) b = J X b - J Y b
  move : ∀ X a b, J (move a X) b = J X (b + a)

variable {J : Observable → Site → ℝ} {X : Observable} {M : ℝ}

private theorem line (hJ : Reading J) (hX : Continuous X) (i : Fin 3) (n : ℕ) (b : Site)
    (h : ∀ j < n, |J (step i X) (b + j • Pi.single i 1)| ≤ M) :
    |J X (b + n • Pi.single i 1) - J X b| ≤ n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := h n (Nat.lt_succ_self n)
    have h₂ := ih fun j hj => h j (hj.trans (Nat.lt_succ_self n))
    have he : J (step i X) (b + n • Pi.single i 1) =
        J X (b + (n+1) • Pi.single i 1) - J X (b + n • Pi.single i 1) := by
      rw [step,hJ.sub _ _ _ (move_continuous hX _) hX,hJ.move,add_assoc,succ_nsmul]
    rw [he] at h₁
    have h₃ := abs_sub_le (J X (b + (n+1) • Pi.single i 1)) (J X (b + n • Pi.single i 1)) (J X b)
    push_cast
    linarith only [h₁,h₂,h₃]

private theorem single_smul (i : Fin 3) (n : ℕ) :
    n • (Pi.single i 1 : Site) = Pi.single i (n:ℤ) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  simp [hj]

private theorem axis_move (hJ : Reading J) (hX : Continuous X) (i : Fin 3) (m : ℤ) (b : Site)
    (h : ∀ c : ℤ, |c| ≤ |m| → |J (step i X) (b + Pi.single i c)| ≤ M) :
    |J X (b + Pi.single i m) - J X b| ≤ m.natAbs * M := by
  rcases Int.eq_nat_or_neg m with ⟨n,rfl | rfl⟩
  · have := line hJ hX i n b fun j hj => by
      rw [single_smul]
      refine h j ?_
      rw [Nat.abs_cast,Nat.abs_cast]
      exact_mod_cast hj.le
    rw [single_smul] at this
    rwa [Int.natAbs_natCast]
  have hl := line hJ hX i n (b + Pi.single i (-(n:ℤ))) fun j hj => by
    rw [single_smul,add_assoc,← Pi.single_add]
    refine h _ ?_
    rw [abs_neg,Nat.abs_cast,abs_le]
    constructor <;> omega
  rw [single_smul,add_assoc,← Pi.single_add,neg_add_cancel,Pi.single_zero,add_zero,
    abs_sub_comm] at hl
  simpa using hl

/-- One long step against unit steps near the base point. -/
theorem along_bound (hJ : Reading J) (hX : Continuous X) (w b : Site)
    (h : ∀ (i : Fin 3) (c : Site), ‖c‖ ≤ ‖w‖ → |J (step i X) (b + c)| ≤ M) :
    |J (along w X) b| ≤ path w * M := by
  let e₀ : Site := Pi.single 0 (w 0)
  let e₁ : Site := Pi.single 1 (w 1)
  let e₂ : Site := Pi.single 2 (w 2)
  have hw : w = e₀ + e₁ + e₂ := by
    funext i
    fin_cases i <;> simp [e₀,e₁,e₂]
  have hc (c : Site) (hc : ∀ i, |c i| ≤ |w i|) : ‖c‖ ≤ ‖w‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
    refine le_trans ?_ (norm_le_pi_norm w i)
    rw [Int.norm_eq_abs,Int.norm_eq_abs]
    exact_mod_cast hc i
  have h₀ := axis_move hJ hX (M := M) 0 (w 0) b fun c hc' => h 0 _ (hc _ fun i => by
    fin_cases i <;> simp [hc'])
  have h₁ := axis_move hJ hX (M := M) 1 (w 1) (b + e₀) fun c hc' => by
    rw [add_assoc]
    exact h 1 _ (hc _ fun i => by fin_cases i <;> simp [e₀,hc'])
  have h₂ := axis_move hJ hX (M := M) 2 (w 2) (b + e₀ + e₁) fun c hc' => by
    rw [add_assoc,add_assoc]
    exact h 2 _ (hc _ fun i => by fin_cases i <;> simp [e₀,e₁,hc'])
  have he : J (along w X) b = (J X (b+e₀+e₁+e₂) - J X (b+e₀+e₁)) +
      (J X (b+e₀+e₁) - J X (b+e₀)) + (J X (b+e₀) - J X b) := by
    rw [along,hJ.sub _ _ _ (move_continuous hX _) hX,hJ.move]
    have : b + w = b + e₀ + e₁ + e₂ := by rw [add_assoc,add_assoc,← add_assoc e₀,← hw]
    rw [this]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₂ h₁)) h₀).trans_eq ?_)
  unfold path
  push_cast
  ring

theorem along_step (w : Site) (i : Fin 3) (X : Observable) :
    along w (step i X) = step i (along w X) := by
  change move w (step i X) - step i X = step i (move w X - X)
  rw [move_step]
  funext σ
  simp only [step,move,Pi.sub_apply]
  ring

theorem chain_step (l : List Site) (i : Fin 3) (X : Observable) :
    step i (chain l X) = chain l (step i X) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change step i (along w (chain l X)) = along w (chain l (step i X))
    rw [← along_step,ih]

theorem chain_continuous (hX : Continuous X) (l : List Site) : Continuous (chain l X) := by
  induction l with
  | nil => exact hX
  | cons w l ih => exact (move_continuous ih w).sub ih

theorem step_several (i : Fin 3) (γ : Fin 3 → ℕ) (X : Observable) :
    step i (several γ X) = several (Pi.single i 1 + γ) X := by
  rw [← several_add]
  fin_cases i <;> simp [several]

theorem order_single (i : Fin 3) (γ : Fin 3 → ℕ) : order (Pi.single i 1 + γ) = order γ + 1 := by
  fin_cases i <;> simp [order] <;> omega

/-- Differences along long vectors, from all unit differences of the same
order near the base point. -/
theorem chain_bound (hJ : Reading J) (hX : Continuous X) (l : List Site) (b : Site) (γ : Fin 3 → ℕ)
    (h : ∀ α : Fin 3 → ℕ, order α = order γ + l.length → ∀ c : Site,
      ‖c‖ ≤ (l.map (‖·‖)).sum → |J (several α X) (b + c)| ≤ M) :
    |J (chain l (several γ X)) b| ≤ ((l.map path).prod : ℕ) * M := by
  induction l generalizing b γ with
  | nil => simpa [chain] using h γ (by simp) 0 (by simp)
  | cons w l ih =>
    have hw := along_bound hJ (X := chain l (several γ X)) (M := ((l.map path).prod : ℕ) * M)
      (chain_continuous (several_continuous hX γ) l) w b
      fun i c hc => by
        rw [chain_step,step_several]
        refine ih (b+c) _ fun α hα a ha => ?_
        rw [add_assoc]
        refine h α (by rw [hα,order_single,List.length_cons]; ring) _ ?_
        rw [List.map_cons,List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add hc ha)
    refine hw.trans_eq ?_
    rw [List.map_cons,List.prod_cons,Nat.cast_mul]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
