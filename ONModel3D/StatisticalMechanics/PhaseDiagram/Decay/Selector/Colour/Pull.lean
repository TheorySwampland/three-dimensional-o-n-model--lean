module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Form

/-! Separating the contractions of two ordinary labels and any number of
diagonal ones. The insertion of the ordinary label in a diagonal label contributes
its cyclic character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Chain (Paint newton paint pullings)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} {D R g : ℕ}

theorem paint_perm {A B : List (Paint N)} (h : A.Perm B) (i j : Fin N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ) :
    paint i j ν L R A = paint i j ν L R B :=
  integral_congr_ae (.of_forall fun _ => (h.map _).prod_eq)

/-- The sum of contractions against a list with distinct indices. -/
theorem pull_sum (α : ℝ) (u : Fin N → ℂ) (f : Space → ℝ) (t : V → Paint N)
    {l : List V} (hl : l.Nodup) (F : List (Paint N) → ℂ)
    (hp : ∀ A B, A.Perm B → F A = F B) :
    ((pullings α u f (l.map t)).map fun r => r.1 * F r.2).sum =
      ∑ v ∈ l.toFinset, ((t v).contract α u f).1 *
        F (((t v).contract α u f).2 ++ (l.erase v).map t) := by
  induction l generalizing F with
  | nil => simp [pullings]
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, pullings, List.sum_cons, List.map_map, Function.comp_def,
      List.toFinset_cons, sum_insert (by simpa using hv : v ∉ l.toFinset),
      List.erase_cons_head]
    refine congrArg₂ (· + ·) rfl ?_
    rw [ih hl (fun W => F (t v :: W)) fun _ _ h => hp _ _ (h.cons _)]
    refine sum_congr rfl fun w hw => congrArg₂ (· * ·) rfl ?_
    have hne : v ≠ w := fun h => hv (h.symm ▸ List.mem_toFinset.mp hw)
    rw [List.erase_cons_tail (by simpa using hne), List.map_cons]
    exact hp _ _ List.perm_middle.symm

variable (E : Frame N)

/-- Ordinary label of a single spin component. -/
def ordinary (a : ZMod 3) (f : Space → ℝ) : Paint N := .leg (Pi.single (E a) 1) f

theorem ordinary_spin (a : ZMod 3) (f : Space → ℝ) (s : Spin N) :
    (ordinary E a f).spin s = (s.val (E a) : ℂ) := by
  simp [ordinary, Paint.spin, Pi.single_apply]

theorem mulVec (p a : ZMod 3) :
    (Matrix.diagonal (color E p)).mulVec (Pi.single (E a) 1) = chi p a • Pi.single (E a) 1 := by
  ext b
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : b = E a
  · rw [h, color_in]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem value_smul (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (u : Fin N → ℂ) (f : Space → ℝ) (z : ℂ) (s : SpinConfiguration N) :
    Paint.value i j ν L R (.leg (z • u) f) s = z * Paint.value i j ν L R (.leg u f) s := by
  simp only [Paint.value, Paint.spin, Paint.window, Paint.unit, Pi.smul_apply, smul_eq_mul,
    ← mul_div_assoc, Finsupp.sum, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
  ring

/-- New ordinary window after contraction at a marked cell. -/
def step (g : ℕ) (z : Cell) (f : Space → ℝ) : Space → ℝ := fun x => bump g z x * newton f x

def mixed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R g : ℕ)
    (z : V → Cell) (c : V → ZMod 3) (S : Finset V) (a : ZMod 3) (f f' : Space → ℝ) : ℂ :=
  ∫ s, (ordinary E a f).value i j ν (4 * D + 1) R s *
    ((ordinary E a f').value i j ν (4 * D + 1) R s * doubles E i j ν D R g z c S s) ∂ν.toMeasure

theorem prod_doubles (D R g : ℕ) (z : V → Cell) (c : V → ZMod 3) {l : List V}
    (hl : l.Nodup) (s : SpinConfiguration N) :
    ((l.map fun v => tensor E (c v) (bump g (z v))).map fun d =>
      d.value i j ν (4 * D + 1) R s).prod = doubles E i j ν D R g z c l.toFinset s := by
  rw [doubles, List.prod_toFinset _ hl, List.map_map]
  rfl

theorem insert_ordinary (D R g : ℕ) (z : V → Cell) (c : V → ZMod 3) {l : List V}
    (hl : l.Nodup) (a p : ZMod 3) (f f' : Space → ℝ) :
    paint i j ν (4 * D + 1) R (ordinary E a f' ::
      .leg ((Matrix.diagonal (color E p)).mulVec (Pi.single (E a) 1)) f ::
        l.map fun v => tensor E (c v) (bump g (z v))) =
      chi p a * mixed E i j ν D R g z c l.toFinset a f f' := by
  rw [paint, mixed, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [List.map_cons, List.prod_cons, prod_doubles E D R g z c hl, mulVec, value_smul,
    ordinary]
  ring

theorem pull_ordinary (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (α : ℝ) (D R g : ℕ) (z : V → Cell) (c : V → ZMod 3) (S : Finset V)
    (a : ZMod 3) (f f' : Space → ℝ) :
    ((pullings α (Pi.single (E a) 1) f (ordinary E a f' ::
      S.toList.map fun v => tensor E (c v) (bump g (z v)))).map fun t =>
        t.1 * paint i j ν (4 * D + 1) R t.2).sum =
    (Hit.pair f' f : ℂ) * (∫ s, doubles E i j ν D R g z c S s ∂ν.toMeasure) +
    ∑ v ∈ S, α * (chi (c v) a * mixed E i j ν D R g z c (S.erase v) a (step g (z v) f) f') := by
  rw [pullings, List.map_cons, List.sum_cons, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [ordinary, Paint.contract, single_one_dotProduct, Pi.single_eq_same, one_mul,
      List.nil_append, paint, prod_doubles E D R g z c S.nodup_toList, toList_toFinset]
    rfl
  · have h1 := pull_sum α (Pi.single (E a) 1) f
      (fun v => tensor E (c v) (bump g (z v))) S.nodup_toList
      (fun W => paint i j ν (4 * D + 1) R (ordinary E a f' :: W)) fun _ _ h =>
        paint_perm (h.cons _) _ _ _ _ _
    rw [toList_toFinset] at h1
    refine h1.trans (sum_congr rfl fun v _ => ?_)
    have h2 : (S.toList.erase v).toFinset = S.erase v := by
      ext w
      rw [List.mem_toFinset, S.nodup_toList.mem_erase_iff, mem_toList, mem_erase]
    rw [← h2]
    exact congrArg (fun w : ℂ => (α : ℂ) * w)
      (insert_ordinary E _ _ _ _ _ (S.nodup_toList.erase v) _ _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
