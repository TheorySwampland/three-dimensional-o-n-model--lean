module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Reading
import Mathlib.Tactic.LinearCombination

/-! The open path series is linear in its source and may be read from either
end, continuity/scalar-variance/transport.md, (7). The integrations at different
sites commute, so a path and its reversal have the same weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function FixedCenter.Large.Wick

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {g h : V → (V → ℝ) → ℝ}
  {f : (V → ℝ) → ℝ}

omit [DecidableEq V] in
theorem continuous_step {F : V → (V → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hF : ∀ i, Continuous (F i)) (i : V) : Continuous fun a => g i a + ∑ x, J i x * F x a :=
  (hg i).add (continuous_finsetSum _ fun x _ => continuous_const.mul (hF x))

theorem path_add (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i)) (i : V) (a : V → ℝ) :
    path J (fun i a => g i a + h i a) i a = path J g i a + path J h i a := by
  have cg (i) := continuous_path (J := J) hg i
  have ch (i) := continuous_path (J := J) hh i
  refine (congrFun (path_unique (J := J) (g := fun i a => g i a + h i a)
    (fun i => (hg i).add (hh i))
    (f := fun i a => path J g i a + path J h i a) (fun i => (cg i).add (ch i)) (fun i => ?_) i)
      a).symm
  funext a
  have h1 := congrFun (sweep_add i (continuous_step (J := J) hg cg i)
    (continuous_step (J := J) hh ch i)) a
  have h2 := congrFun (path_eq (J := J) hg i) a
  have h3 := congrFun (path_eq (J := J) hh i) a
  rw [h2, h3, ← h1]
  congr 1
  funext b
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem path_const_mul (c : ℝ) (hg : ∀ i, Continuous (g i)) (i : V) (a : V → ℝ) :
    path J (fun i a => c * g i a) i a = c * path J g i a := by
  have cg (i) := continuous_path (J := J) hg i
  refine (congrFun (path_unique (J := J) (g := fun i a => c * g i a)
    (fun i => continuous_const.mul (hg i))
    (f := fun i a => c * path J g i a) (fun i => continuous_const.mul (cg i)) (fun i => ?_) i)
      a).symm
  funext a
  have h1 := congrFun (sweep_const_mul i c fun a => g i a + ∑ x, J i x * path J g x a) a
  have h2 := congrFun (path_eq (J := J) hg i) a
  rw [h2, ← h1]
  congr 1
  funext b
  rw [mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _)

theorem path_zero (i : V) (a : V → ℝ) : path J (fun _ _ => 0) i a = 0 := by
  have h := path_const_mul (J := J) (g := fun _ _ => 0) 0 (fun _ => continuous_const) i a
  simpa using h

theorem path_sum {ι : Type*} (s : Finset ι) {g : ι → V → (V → ℝ) → ℝ}
    (hg : ∀ k i, Continuous (g k i)) (i : V) (a : V → ℝ) :
    path J (fun i a => ∑ k ∈ s, g k i a) i a = ∑ k ∈ s, path J (g k) i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using path_zero i a
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [path_add (hg k) (fun i => continuous_finsetSum _ fun k _ => hg k i), ih]

/-- The source `f` placed at the site `j`. -/
def pin (f : (V → ℝ) → ℝ) (j i : V) (a : V → ℝ) : ℝ := if i = j then f a else 0

omit [Fintype V] in
theorem continuous_pin (hf : Continuous f) (j i : V) : Continuous (pin f j i) := by
  unfold pin
  split_ifs
  exacts [hf, continuous_const]

/-- A path from `i` to `j` and its reversal have the same weight. -/
theorem path_swap (hJ : ∀ x y, J x y = J y x) (hf : Continuous f) (i j : V) :
    path J (pin f j) i = path J (pin f i) j := by
  let δ (i j : V) : ℝ := if i = j then 1 else 0
  have hδ (i j : V) (a : V → ℝ) : pin f j i a = δ i j * f a := by simp [pin, δ]
  let T (i j : V) := path J (pin f j) i
  have cT (i j) : Continuous (T i j) := continuous_path (continuous_pin hf j) i
  have eT (i j) (a : V → ℝ) : T i j a = δ i j * sweep i f a + ∑ x, J i x * sweep i (T x j) a := by
    have h := congrFun (path_eq (J := J) (continuous_pin hf j) i) a
    simp only [hδ] at h
    rw [show T i j a = _ from h, congrFun (sweep_linear i (δ i j) (J i) hf fun x => cT x j) a]
  let T' (i j : V) : (V → ℝ) → ℝ := sweep j fun a => δ i j * f a + ∑ y, J j y * T i y a
  have cs (i j) : Continuous fun a => δ i j * f a + ∑ y, J j y * T i y a :=
    (continuous_const.mul hf).add (continuous_finsetSum _ fun y _ => continuous_const.mul (cT i y))
  have cT' (i j) : Continuous (T' i j) := continuous_sweep j (cs i j)
  have cS (i) : Continuous (sweep i f) := continuous_sweep i hf
  have cW (i x y) : Continuous (sweep i (T x y)) := continuous_sweep i (cT x y)
  have key (i j : V) (a : V → ℝ) :
      T' i j a = sweep i (fun a => δ i j * f a + ∑ x, J i x * T' x j a) a := by
    have h1 : T' i j a = δ i j * sweep j f a + ∑ y, J j y * sweep j (T i y) a :=
      congrFun (sweep_linear j (δ i j) (J j) hf fun y => cT i y) a
    have h2 (y : V) : sweep j (T i y) a =
        δ i y * sweep j (sweep i f) a + ∑ x, J i x * sweep j (sweep i (T x y)) a := by
      rw [show T i y = _ from funext (eT i y)]
      exact congrFun (sweep_linear j (δ i y) (J i) (cS i) fun x => cW i x y) a
    have h3 (x : V) : sweep i (T' x j) a =
        δ x j * sweep j (sweep i f) a + ∑ y, J j y * sweep j (sweep i (T x y)) a := by
      rw [show T' x j = sweep j _ from rfl, sweep_comm i j (cs x j),
        sweep_linear i (δ x j) (J j) hf fun y => cT x y]
      exact congrFun (sweep_linear j (δ x j) (J j) (cS i) fun y => cW i x y) a
    rw [congrFun (sweep_linear i (δ i j) (J i) hf fun x => cT' x j) a, h1]
    simp only [h2, h3, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have e1 : δ i j * sweep j f a = δ i j * sweep i f a := by
      by_cases h : i = j
      · rw [h]
      · simp [δ, h]
    have e2 : ∑ y, J j y * (δ i y * sweep j (sweep i f) a) =
        ∑ x, J i x * (δ x j * sweep j (sweep i f) a) := by simp [δ, hJ i j]
    have e3 : ∑ y, ∑ x, J j y * (J i x * sweep j (sweep i (T x y)) a) =
        ∑ x, ∑ y, J i x * (J j y * sweep j (sweep i (T x y)) a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    rw [e1, e2, e3]
  have h1 (i j : V) : T' i j = T i j :=
    path_unique (f := fun i => T' i j) (continuous_pin hf j) (fun i => cT' i j)
      (fun i => by simpa only [hδ] using funext (key i j)) i
  have h2 (x y : V) : δ x y = δ y x := by simp [δ, eq_comm]
  exact path_unique (f := fun j => T i j) (continuous_pin hf i) (fun j => cT i j)
    (fun j => by
      simp only [hδ, h2 j i]
      exact (h1 i j).symm) j


end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
