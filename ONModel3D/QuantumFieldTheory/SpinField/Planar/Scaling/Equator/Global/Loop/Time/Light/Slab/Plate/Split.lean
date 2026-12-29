module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Window
import Mathlib.Tactic.FinCases

/-! # Moving one of two separated angular windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Slab.Tilt (Layer halfMap halfMap_ne_zero)

theorem Bounded.expand {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {N : ℕ} {K : Matrix I I ℂ} {p : ℝ} {a b : ℤ} {h k : ℕ} {f : (ZMod N → I) → ℂ}
    (hf : Bounded K p a h f) (he : ∀ i j, K i j ≠ 0) (hp : ‖K‖ ≤ Real.exp p)
    (hb : b ≤ a) (hk : a+h ≤ b+k) : Bounded K p b k f := by
  let r := (a-b).toNat
  let s := (b+k-(a+h)).toNat
  have hl : a = b + (r:ℤ) := by dsimp [r]; omega
  have ht : r+h+s = k := by dsimp [r,s]; omega
  have hg := (Bounded.blank he hp b r).mul hf hl
  have hg' := hg.mul (Bounded.blank he hp (a+h) s) (by omega)
  simpa only [one_mul,mul_one,ht] using hg'

variable {I : Type*} [DecidableEq I] {n : ℕ}

/-- Move only the selected events in both time and x. -/
def east (E : I → Event n) (S : Finset I) (u : ℤ) (i : I) :=
  if i ∈ S then (E i).move u u 0 else E i

/-- Move only the selected events in both time and y. -/
def north (E : I → Event n) (S : Finset I) (u : ℤ) (i : I) :=
  if i ∈ S then (E i).move u 0 u else E i

private theorem move_zero (E : Event n) : E.move 0 0 0 = E := by
  have hz : ![(0:ℤ),0] = (0:UniqueCFT.Entropy.Sweep.Site) := by
    funext i
    fin_cases i <;> rfl
  simp [Event.move,Pose.move,hz]

@[simp] theorem east_zero (E : I → Event n) (S : Finset I) : east E S 0 = E := by
  funext i
  simp [east,move_zero]

@[simp] theorem north_zero (E : I → Event n) (S : Finset I) : north E S 0 = E := by
  funext i
  simp [north,move_zero]

theorem north_swap (E : I → Event n) (S : Finset I) (u : ℤ) :
    (fun i => (north E S u i).swap) = east (fun i => (E i).swap) S u := by
  funext i
  by_cases hi : i ∈ S
  · have he : ((E i).pose.a + ![0,u]) ∘ (Equiv.swap 0 1) =
        (E i).pose.a ∘ (Equiv.swap 0 1) + ![u,0] := by
      funext j
      fin_cases j <;> simp <;> rfl
    simp only [east,north,ite_eq_left hi,Event.swap,Event.move,Pose.swap,Pose.move,he]
  · simp [east,north,hi]

variable [Fintype I] {T m b : ℕ+} {r h k R d N : ℕ} {a M q : ℝ} {u s τ : ℤ}
  {S : Finset I} {E : I → Event n}

/-- Each group of insertions contributes one function on angled paths. -/
def angledProduct (T m b : ℕ+) (S : Finset I) (E : I → Event n)
    (x : ZMod m.val → Layer n T b) : ℂ :=
  ∏ i ∈ S, (E i).angled x

theorem split_angled (hm : m.val ∣ T.val) (E : I → Event n) (S : Finset I) (u : ℤ) :
    average T m b Finset.univ (east E S u) =
      (Real.exp (-reference T m b) : ℂ) * total (halfMap n T b)
        (((angledProduct T m b S E) ∘ diagonal u) * angledProduct T m b Sᶜ E) := by
  rw [average,Event.total_angled _ _ hm]
  apply congrArg (_ * ·)
  apply congrArg (total _)
  funext x
  rw [← Finset.prod_mul_prod_compl S,Pi.mul_apply,Function.comp_apply,angledProduct,angledProduct]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
    (Finset.prod_congr rfl fun i hi => ?_)
  · rw [east,ite_eq_left hi,Event.angled_diagonal]
  · rw [east,ite_eq_right (Finset.mem_compl.mp hi)]

theorem Budget.move_angle (hc : Budget n r T m b a M)
    (hg : Gaps N d r R R q)
    (h₁ : Bounded (halfMap n T b) (T.val*(b.val*a)) u h (angledProduct T m b S E))
    (h₂ : Bounded (halfMap n T b) (T.val*(b.val*a)) (u+h+2*R) k (angledProduct T m b Sᶜ E))
    (hN : 2*R+h+2*R+k = m.val) :
    Samples N (Real.exp M) q
      (fun j : ℤ => average T m b Finset.univ (east E S (d*j))) :=
  hg.angled hc.angle_trace h₁ h₂ hN hc.angle_cost (fun _ _ => split_angled hc.first_dvd _ _ _)

/-- The two groups need only fit into suitable strips. Fixed padding
absorbs every unused part of the complement of the moving plate. -/
theorem Budget.two (hc : Budget n r T m b a M)
    (hg : Gaps N d r R R q) (hw : Window T h R r)
    (h₁ : Placed S E T m b u τ h R) (h₂ : Placed Sᶜ E T m b s τ h R)
    (hl : u+h+2*R ≤ s) (hr : s+h+2*R ≤ u+m.val) :
    Samples N (Real.exp M) q (fun j : ℤ => average T m b Finset.univ (east E S (d*j))) := by
  let k := m.val-(2*R+h+2*R)
  refine hc.move_angle (k := k) hg (h₁.bounded hc hw)
    ((h₂.bounded hc hw).expand (halfMap_ne_zero _ _ _) hc.angle_norm hl ?_) ?_
  · dsimp [k]
    omega
  · dsimp [k]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
