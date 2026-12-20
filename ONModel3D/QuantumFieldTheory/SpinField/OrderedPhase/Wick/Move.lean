module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.FunProp

/-! Relative translations of two separated groups of marked points.
The diagonal normals are unnormalized. A single coordinate or a sum of
two coordinates suffices to break every tie between distinct points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation Filter
open scoped Topology

inductive Normal
  | axis (i : Fin 3)
  | diagonal (i j : Fin 3) (hij : i ≠ j)

def Normal.level : Normal → Point 2 → ℝ
  | .axis i => fun x => x i
  | .diagonal i j _ => fun x => x i + x j

def Normal.vector : Normal → Point 2
  | .axis i => Pi.single i 1
  | .diagonal i j _ => Pi.single i 1 + Pi.single j 1

theorem Normal.continuous_level (w : Normal) : Continuous w.level := by
  cases w <;> simp only [level] <;> fun_prop

variable {n : ℕ}

def gap (w : Normal) (s : Finset (Fin n)) (x : Config 2 n) : Prop :=
  ∀ i ∉ s, ∀ j ∈ s, w.level (x i) < w.level (x j)

def move (w : Normal) (s : Finset (Fin n)) (t : ℝ) (x : Config 2 n) : Config 2 n :=
  fun i => if i ∈ s then x i + t • w.vector else x i

def GapInvariant (P : Config 2 n → Prop) : Prop :=
  ∀ (w : Normal) (s : Finset (Fin n)) (t : ℝ) (x : Config 2 n),
    gap w s x → gap w s (move w s t x) → (P x ↔ P (move w s t x))

def Untied (x : Config 2 n) : Prop :=
  ∀ j : Fin 3, Function.Injective fun i => x i j

def ConstantNear (P : Config 2 n → Prop) (x : Config 2 n) : Prop :=
  ∀ᶠ y in 𝓝 x, P y ↔ P x

theorem move_zero (w : Normal) (s : Finset (Fin n)) (x : Config 2 n) :
    move w s 0 x = x := by ext; simp [move]

theorem move_move (w : Normal) (s : Finset (Fin n)) (t u : ℝ) (x : Config 2 n) :
    move w s t (move w s u x) = move w s (u + t) x := by
  funext i
  by_cases h : i ∈ s <;> simp [move,h,add_smul,add_assoc]

theorem continuous_move (w : Normal) (s : Finset (Fin n)) (t : ℝ) :
    Continuous (move w s t) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s <;> simp only [move,hi,ite_true,ite_false] <;> fun_prop

theorem continuous_move_time (w : Normal) (s : Finset (Fin n)) (x : Config 2 n) :
    Continuous (fun t => move w s t x) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s <;> simp only [move,hi,ite_true,ite_false] <;> fun_prop

theorem gap_near {w : Normal} {s : Finset (Fin n)} {x : Config 2 n}
    (h : gap w s x) : ∀ᶠ y in 𝓝 x, gap w s y := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro hi
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro hj
  exact ((w.continuous_level.comp (continuous_apply i)).continuousAt.eventually_lt
    (w.continuous_level.comp (continuous_apply j)).continuousAt (h i hi j hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
