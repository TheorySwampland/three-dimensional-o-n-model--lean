module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result

/-! The recursion of leg weights with windows as ordinary legs, offdiagonal/window.md and
arrival/remote.md. Every window has a fixed sign, so two far windows of the same sign
never meet, and a window occurs in at most one of the two tables of an exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}
  {I O : Type}

/-- The windows of a table. -/
def loose (P : Multiset (Growth.Leg I O)) : Multiset O :=
  P.filterMap fun | .free o => some o | _ => none

theorem loose_mono {P Q : Multiset (Growth.Leg I O)} (h : P ≤ Q) : loose P ≤ loose Q :=
  Multiset.filterMap_le_filterMap _ h

theorem loose_add (P Q : Multiset (Growth.Leg I O)) : loose (P + Q) = loose P + loose Q :=
  Multiset.filterMap_add _ _ _

theorem loose_free (o : O) : loose ({.free o} : Multiset (Growth.Leg I O)) = {o} := rfl

theorem loose_cons (a : Growth.Leg I O) (P : Multiset (Growth.Leg I O)) :
    loose (a ::ₘ P) = loose {a} + loose P := by
  rw [← Multiset.singleton_add,loose_add]

theorem loose_zero {P : Multiset (Growth.Leg I O)} (h : ∀ o, .free o ∉ P) : loose P = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun o ho => ?_
  obtain ⟨a,ha,he⟩ := (Multiset.mem_filterMap _ _).mp ho
  cases a with
  | fix k => simp at he
  | aux k => simp at he
  | free o' => exact h o' ha

/-- The windows `P₀` and `M₀` occur at most once, on opposite sides. -/
def Fit (P₀ M₀ : Finset O) (P M : Multiset (Growth.Leg I O)) : Prop :=
  (loose P ≤ P₀.val ∧ loose M ≤ M₀.val) ∨ (loose P ≤ M₀.val ∧ loose M ≤ P₀.val)

theorem Fit.mono {P₀ M₀ : Finset O} {P M P' M' : Multiset (Growth.Leg I O)} (h : Fit P₀ M₀ P M)
    (hP : loose P' ≤ loose P) (hM : loose M' ≤ loose M) : Fit P₀ M₀ P' M' :=
  h.imp (fun h => ⟨hP.trans h.1,hM.trans h.2⟩) fun h => ⟨hP.trans h.1,hM.trans h.2⟩

theorem Fit.swap {P₀ M₀ : Finset O} {P M : Multiset (Growth.Leg I O)} :
    Fit P₀ M₀ P M ↔ Fit P₀ M₀ M P := by
  unfold Fit; tauto

/-- The window of a leg. -/
def load (x : I → Site) (f : O → Window) (r : I → ℕ) : Growth.Leg I O → Window
  | .fix k => unit (x k)
  | .aux k => unit (x k + axis (r k))
  | .free o => f o

open scoped Classical in
/-- The mean of a table in which every window occurs at most once. -/
def loaded (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P₀ M₀ : Finset O)
    (x : I → Site) (f : O → Window) (r : I → ℕ) (P M : Multiset (Growth.Leg I O)) : ℝ :=
  if Fit P₀ M₀ P M then windowed i j ν (P.map (load x f r)) (M.map (load x f r)) else 0

theorem unit_nonneg (x : Site) : (0 : Window) ≤ unit x := Finsupp.single_nonneg.mpr zero_le_one

theorem unit_ne_zero (x : Site) : unit x ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero

/-- Auxiliary distances of the doubles at `x` and the readings of the windows `f` against
one or two sites. A window has the weight `w`, a leg of a double centre its usual one. -/
structure Loaded (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ c L C K : ℝ)
    (x : I → Site) (f : O → Window) (d r : I → ℕ) (w : O → ℝ) (P₀ M₀ : Finset O) : Prop where
  choice : ∀ k, Choice i j ν ρ c L C (d k) (r k)
  between : ∀ k l, k ≠ l → d k ≤ radius (x k - x l)
  window : ∀ o, 0 ≤ f o ∧ f o ≠ 0
  weight : ∀ o, 0 ≤ w o
  inner : ∀ o k, two i j ν (unit (x k)) (f o) ≤ √(axial i j ν (d k / 4)) * w o ∧
    two i j ν (unit (x k + axis (r k))) (f o) ≤ √(axial i j ν (d k / 4)) * w o
  outer : ∀ o ∈ P₀, ∀ o' ∈ M₀, two i j ν (f o) (f o') ≤ w o * w o'
  own : ∀ k o, windowed i j ν {unit (x k),unit (x k)} {unit (x k + axis (r k)),f o} ≤
    K * (envelope i j ν ρ (r k) * (√(axial i j ν (r k)) * w o))
  mixed : ∀ k o l, l ≠ k → windowed i j ν {unit (x k),unit (x k)} {unit (x l),f o} ≤
      K * (envelope i j ν ρ (r k) * (√(axial i j ν (d l / 4)) * w o)) ∧
    windowed i j ν {unit (x k),unit (x k)} {unit (x l + axis (r l)),f o} ≤
      K * (envelope i j ν ρ (r k) * (√(axial i j ν (d l / 4)) * w o))
  both : ∀ k o o', o ≠ o' → ((o ∈ P₀ ∧ o' ∈ P₀) ∨ (o ∈ M₀ ∧ o' ∈ M₀)) →
    windowed i j ν {unit (x k),unit (x k)} {f o,f o'} ≤
      K * (envelope i j ν ρ (r k) * (w o * w o'))

variable {c L C K : ℝ} {x : I → Site} {f : O → Window} {d r : I → ℕ} {w : O → ℝ}
  {P₀ M₀ : Finset O}

theorem load_nonneg (hf : ∀ o, 0 ≤ f o) (a : Growth.Leg I O) : 0 ≤ load x f r a := by
  cases a with
  | fix k => exact unit_nonneg _
  | aux k => exact unit_nonneg _
  | free o => exact hf o

theorem loaded_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (hf : ∀ o, 0 ≤ f o)
    (P M : Multiset (Growth.Leg I O)) : 0 ≤ loaded i j ν P₀ M₀ x f r P M := by
  rw [loaded]
  split_ifs
  · refine Duration.windowed_nonneg h hij (fun v hv => ?_) fun v hv => ?_ <;>
    · obtain ⟨a,-,rfl⟩ := Multiset.mem_map.mp hv
      exact load_nonneg hf a
  · exact le_rfl

variable [DecidableEq I] [DecidableEq O]

/-- The exchange keeps the sign of every window, so all its tables stay admissible. -/
theorem loaded_exchange (h : BoundaryState β ν) (hij : i ≠ j) (hf : ∀ o, 0 ≤ f o ∧ f o ≠ 0)
    (n : ℕ) (Γ E P M P' M' : Multiset (Growth.Leg I O))
    (hc : (Γ+E+Γ+E+P+M+P'+M').card ≤ n) (hs : ∀ o, .free o ∉ Γ+E+P'+M') (a : Growth.Leg I O)
    (ha : a ∈ P) :
    loaded i j ν P₀ M₀ x f r (Γ+P) (E+M) * loaded i j ν P₀ M₀ x f r (Γ+P') (E+M') ≤
      (n * 4 ^ (n - 2)) *
        ((M.map fun y => loaded i j ν P₀ M₀ x f r (Γ+P.erase a) (E+M.erase y) *
          loaded i j ν P₀ M₀ x f r (Γ+a::ₘP') (E+y::ₘM')).sum +
        (P'.map fun y => loaded i j ν P₀ M₀ x f r (Γ+y::ₘP.erase a) (E+M) *
          loaded i j ν P₀ M₀ x f r (Γ+a::ₘP'.erase y) (E+M')).sum) := by
  have nn := loaded_nonneg (P₀ := P₀) (M₀ := M₀) (x := x) (r := r) h hij fun o => (hf o).1
  by_cases hF : Fit P₀ M₀ (Γ+P) (E+M)
  swap
  · rw [loaded,ite_eq_right hF,zero_mul]
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;>
    · refine Multiset.sum_nonneg fun t ht => ?_
      obtain ⟨y,-,rfl⟩ := Multiset.mem_map.mp ht
      exact mul_nonneg (nn _ _) (nn _ _)
  have no {Q : Multiset (Growth.Leg I O)} (hQ : Q ≤ Γ+E+P'+M') : loose Q = 0 :=
    loose_zero fun o ho => hs o (Multiset.mem_of_le hQ ho)
  have zΓ : loose Γ = 0 := no (by rw [add_assoc,add_assoc]; exact Multiset.le_add_right _ _)
  have zE : loose E = 0 := no (by
    rw [add_comm Γ E,add_assoc,add_assoc]; exact Multiset.le_add_right _ _)
  have zP' : loose P' = 0 := no (by
    rw [add_right_comm]; exact Multiset.le_add_left _ _)
  have zM' : loose M' = 0 := no (Multiset.le_add_left _ _)
  have zy {y} (hy : y ∈ P') : loose {y} = 0 := by
    have := loose_mono (Multiset.singleton_le.mpr hy)
    rw [zP'] at this
    exact le_antisymm this (Multiset.zero_le _)
  have ea : loose ({a} : Multiset (Growth.Leg I O)) ≤ loose P :=
    loose_mono (Multiset.singleton_le.mpr ha)
  have hP := loose_mono (Multiset.erase_le a P)
  have fit {A B : Multiset (Growth.Leg I O)} (hA : loose A ≤ loose P) (hB : loose B ≤ loose M) :
      loaded i j ν P₀ M₀ x f r A B = windowed i j ν (A.map (load x f r)) (B.map (load x f r)) := by
    refine ite_eq_left (hF.mono ?_ ?_) <;> rw [loose_add]
    · rw [zΓ,zero_add]; exact hA
    · rw [zE,zero_add]; exact hB
  have hm := windowed_multiple (load x f r) h hij (load_nonneg fun o => (hf o).1) (fun a => by
      cases a with
      | fix k => exact unit_ne_zero _
      | aux k => exact unit_ne_zero _
      | free o => exact (hf o).2) n Γ E P M P' M' a ha (by
        simp only [Multiset.card_add] at hc; omega)
  rw [fit (by rw [loose_add,zΓ,zero_add]) (by rw [loose_add,zE,zero_add]),
    fit (by rw [loose_add,zΓ,zP',zero_add]; exact Multiset.zero_le _)
      (by rw [loose_add,zE,zM',zero_add]; exact Multiset.zero_le _)]
  refine hm.trans_eq (congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_))
  · refine congrArg _ (Multiset.map_congr rfl fun y hy => ?_)
    have ey := loose_mono (Multiset.singleton_le.mpr hy)
    rw [fit (by rw [loose_add,zΓ,zero_add]; exact hP)
        (by rw [loose_add,zE,zero_add]; exact loose_mono (Multiset.erase_le y M)),
      fit (by rw [loose_add,loose_cons,zΓ,zP',zero_add,add_zero]; exact ea)
        (by rw [loose_add,loose_cons,zE,zM',zero_add,add_zero]; exact ey)]
  · refine congrArg _ (Multiset.map_congr rfl fun y hy => ?_)
    have zr : loose (P'.erase y) = 0 :=
      le_antisymm ((loose_mono (Multiset.erase_le y P')).trans_eq zP') (Multiset.zero_le _)
    rw [fit (by rw [loose_add,loose_cons,zΓ,zy hy,zero_add,zero_add]; exact hP)
        (by rw [loose_add,zE,zero_add]),
      fit (by rw [loose_add,loose_cons,zΓ,zr,zero_add,add_zero]; exact ea)
        (by rw [loose_add,zE,zM',zero_add]; exact Multiset.zero_le _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
