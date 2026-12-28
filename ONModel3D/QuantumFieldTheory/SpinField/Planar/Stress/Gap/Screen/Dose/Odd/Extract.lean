module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Bridge

/-!
# Extracting one path from a magnetic word
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace


open Positive.Plane (axis axis_inner)
open Predict (shell_add shell_sum shell_const_mul continuous_shell)

variable {V ι : Type} [Fintype V] {J : V → V → ℝ} {h : V → SpinSpace 2}

def moment (J : V → V → ℝ) (h : V → SpinSpace 2) (k : ι → Fin (2 : ℕ+))
    (p : ι → V → ℝ) (s : Finset ι) : (V → ℝ) → ℝ :=
  Predict.shell J h (word k p s)

theorem continuous_moment (k : ι → Fin (2 : ℕ+)) (p : ι → V → ℝ) (s : Finset ι) :
    Continuous (moment J h k p s) :=
  continuous_shell (continuous_word k p s)

variable [DecidableEq V]

theorem shell_source (hJ : ∀ i j, J i j = J j i)
    {f : (V → SpinSpace 2) → ℝ} {df : V → (V → SpinSpace 2) → SpinSpace 2 →L[ℝ] ℝ}
    (hf : Continuous f) (hd : ∀ i, Continuous (df i))
    (he : ∀ i z, HasFDerivAt (fun w => f (Function.update z i w)) (df i z) (z i))
    (a : Fin (2 : ℕ+)) (i : V) :
    Predict.shell J h (fun z => z i a * f z) =
      path J (fun j r => h j a * Predict.shell J h f r +
        Predict.shell J h (fun z => df j z (axis a)) r) i := by
  have cf (i : V) : Continuous fun z => df i z (axis a) := (hd i).clm_apply continuous_const
  have cg (i : V) : Continuous fun z : V → SpinSpace 2 => z i a * f z := by
    simpa only [axis_inner] using (Predict.continuous_spin (axis a) i).fun_mul hf
  refine path_unique (f := fun i => Predict.shell J h (fun z => z i a * f z))
    (fun j => (continuous_const.mul (continuous_shell hf)).add (continuous_shell (cf j)))
    (fun j => continuous_shell (cg j)) ?_ i
  intro j
  have ht := Predict.shell_leg (h := h) hJ (hd j) j hf (he j) (axis a)
  simp only [Predict.inner_force, axis_inner] at ht
  rw [ht]
  refine congrArg (sweep j) (funext fun r => ?_)
  let F (z : V → SpinSpace 2) := h j a * f z
  let G (k : V) (z : V → SpinSpace 2) := J j k * (z k a * f z)
  have hF : Continuous F := continuous_const.mul hf
  have hG (k : V) : Continuous (G k) := continuous_const.mul (cg k)
  have hh (z : V → SpinSpace 2) :
      df j z (axis a) + f z * (h j a + ∑ k, J j k * z k a) =
        (F z + df j z (axis a)) + ∑ k, G k z := by
    rw [mul_add, Finset.mul_sum]
    simp only [F, G, mul_comm, mul_left_comm, add_assoc, add_comm, add_left_comm]
  simp only [hh]
  rw [shell_add (f := fun z => F z + df j z (axis a))
      (g := fun z => ∑ k, G k z) (hF.add (cf j)) (continuous_finsetSum _ fun k _ => hG k),
    shell_add hF (cf j), shell_sum _ hG]
  simp only [F, G, shell_const_mul, Pi.mul_apply, Pi.add_apply]

variable [DecidableEq ι]

def partner (k : ι → Fin (2 : ℕ+)) (p : ι → V → ℝ) (a : Fin (2 : ℕ+)) (j : ι) (x : V) : ℝ :=
  if k j = a then p j x else 0

/-- A leg either reaches the corresponding field or is paired
with another leg of the same color. -/
theorem extract (hJ : ∀ i j, J i j = J j i)
    (k : ι → Fin (2 : ℕ+)) (p : ι → V → ℝ) {s : Finset ι} {j : ι} (hj : j ∉ s) (r : V → ℝ) :
    moment J h k p (insert j s) r =
      bridge J (p j) (fun y => h y (k j)) (moment J h k p s) r +
        ∑ t ∈ s, bridge J (p j) (partner k p (k j) t) (moment J h k p (s.erase t)) r := by
  let f (x : V) (z : V → SpinSpace 2) := p j x * (z x (k j) * word k p s z)
  have hf (x : V) : Continuous (f x) := by
    unfold f
    exact continuous_const.mul (by simpa only [axis_inner] using
      (Predict.continuous_spin (axis (k j)) x).fun_mul (continuous_word k p s))
  have he : word k p (insert j s) = fun z => ∑ x, f x z := by
    funext z
    simp only [word, Finset.prod_insert hj, leg, Finset.sum_mul, f, mul_assoc]
  let A (x : V) (z : V → ℝ) := h x (k j) * moment J h k p s z
  let B (t : ι) (x : V) (z : V → ℝ) :=
    partner k p (k j) t x * moment J h k p (s.erase t) z
  have ha (x : V) : Continuous (A x) := continuous_const.mul (continuous_moment ..)
  have hb (t : ι) (x : V) : Continuous (B t x) := continuous_const.mul (continuous_moment ..)
  have hd (x : V) :
      Predict.shell J h (fun z => slope k p s x z (axis (k j))) =
        fun z => ∑ t ∈ s, B t x z := by
    funext z
    simp only [slope_apply]
    rw [shell_sum (f := fun t y => (if k t = k j then p t x else 0) * word k p (s.erase t) y) s
      (fun t => continuous_const.mul (continuous_word k p (s.erase t)))]
    simp only [B, partner, moment, shell_const_mul]
  have hp (x : V) : Predict.shell J h (f x) r =
      p j x * (path J A x r + ∑ t ∈ s, path J (B t) x r) := by
    unfold f
    rw [shell_const_mul, shell_source hJ (continuous_word k p s) (continuous_slope k p s)
      (word_deriv k p s)]
    simp only [hd]
    change p j x * path J (fun i u => A i u + ∑ t ∈ s, B t i u) x r = _
    rw [Mark.path_add (h := fun i u => ∑ t ∈ s, B t i u) ha
      (fun i => continuous_finsetSum _ fun t _ => hb t i), Mark.path_sum s hb]
  rw [moment, he, shell_sum _ hf]
  simp only [hp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
