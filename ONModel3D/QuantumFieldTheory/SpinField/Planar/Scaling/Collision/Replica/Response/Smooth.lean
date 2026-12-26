module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Build observables from continuous functions of the common angle and
polynomials in the sine coordinates. Only the latter are differentiated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Smooth

variable {I : Type} {P Q : Test I}

theorem continuous (hP : Smooth P) : Continuous (Function.uncurry P) := hP.1

theorem alpha {f : (I → Circle) → ℝ} (hf : Continuous f) :
    Smooth (fun u _ => f u) := by
  refine ⟨hf.comp continuous_fst, ?_⟩
  intro _ a
  refine ⟨fun _ _ => 0, continuous_const, ?_⟩
  intro u y β w _ _
  rw [mul_zero]
  exact hasDerivAt_const 0 (f u)

theorem const (c : ℝ) : Smooth (I := I) (fun _ _ => c) := alpha continuous_const

theorem zero : Smooth (0 : Test I) := const 0

theorem one : Smooth (1 : Test I) := const 1

theorem coord (i : I) : Smooth (fun _ y => y i) := by
  refine ⟨(continuous_apply i).comp continuous_snd, ?_⟩
  intro _ a
  refine ⟨fun _ _ => (Pi.single a 1 : I → ℝ) i, continuous_const, ?_⟩
  intro u y β w _ hd
  exact (hd.mul_const ((Pi.single a 1 : I → ℝ) i)).const_add (y i)

theorem add (hP : Smooth P) (hQ : Smooth Q) :
    Smooth (fun u y => P u y + Q u y) := by
  refine ⟨hP.1.add hQ.1, ?_⟩
  intro _ a
  obtain ⟨D, hD, dP⟩ := hP.2 a
  obtain ⟨E, hE, dQ⟩ := hQ.2 a
  refine ⟨fun u y => D u y + E u y, hD.add hE, ?_⟩
  intro u y β w h hd
  rw [mul_add]
  exact (dP u y β w h hd).add (dQ u y β w h hd)

theorem mul (hP : Smooth P) (hQ : Smooth Q) :
    Smooth (fun u y => P u y * Q u y) := by
  refine ⟨hP.1.mul hQ.1, ?_⟩
  intro _ a
  obtain ⟨D, hD, dP⟩ := hP.2 a
  obtain ⟨E, hE, dQ⟩ := hQ.2 a
  refine ⟨fun u y => D u y * Q u y + P u y * E u y,
    (hD.mul hQ.1).add (hP.1.mul hE), ?_⟩
  intro u y β w h hd
  refine ((dP u y β w h hd).mul (dQ u y β w h hd)).congr_deriv ?_
  simp only [h, zero_smul, add_zero]
  ring

theorem const_mul (hP : Smooth P) (c : ℝ) :
    Smooth (fun u y => c * P u y) := (const c).mul hP

theorem mul_const (hP : Smooth P) (c : ℝ) :
    Smooth (fun u y => P u y * c) := hP.mul (const c)

theorem neg (hP : Smooth P) : Smooth (fun u y => -P u y) := by
  simpa only [neg_one_mul] using hP.const_mul (-1)

theorem sub (hP : Smooth P) (hQ : Smooth Q) :
    Smooth (fun u y => P u y - Q u y) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

theorem pow (hP : Smooth P) (n : ℕ) : Smooth (fun u y => P u y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (I := I) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hP

theorem finsetSum {J : Type*} (s : Finset J) (F : J → Test I)
    (h : ∀ i ∈ s, Smooth (F i)) :
    Smooth (fun u y => ∑ i ∈ s, F i u y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (I := I) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem word (l : List I) : Smooth (fun _ y => Endpoint.Fold.word y l) := by
  induction l with
  | nil => exact const 1
  | cons i l ih => exact (coord i).mul ih

variable [Fintype I] (w : I → ℝ)

theorem probe : Smooth (Response.probe w) :=
  finsetSum Finset.univ (fun i _ y => w i * (1 - 2 * y i ^ 2)) fun i _ =>
    ((const 1).sub (((coord i).pow 2).const_mul 2)).const_mul (w i)

theorem reward (K ε : ℝ) (L : List I) : Smooth (Response.reward w K ε L) :=
  (word L).mul ((const K).sub ((probe w).const_mul ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Smooth
