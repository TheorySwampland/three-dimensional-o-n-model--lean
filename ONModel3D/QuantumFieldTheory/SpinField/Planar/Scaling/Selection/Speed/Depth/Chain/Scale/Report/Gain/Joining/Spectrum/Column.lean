module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.History
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Work with the differences of the clipped stationary columns.
Their recurrence contains only consecutive errors, even if the
stationary source has no small norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

variable {x : Base β K p}

variable {G : ℕ → Hilbert p}

section

def delta (G : ℕ → Hilbert p) (i : ℕ) := G (i+1) - G i

def error (x : Base β K p) (Z : Hilbert p) (G : ℕ → Hilbert p) (i : ℕ) :=
  G (i+1) - x.step (G i) - Z

structure Sequence (x : Base β K p) (k : ℕ) (d D e : ℝ) (Z : Hilbert p)
    (G : ℕ → Hilbert p) : Prop where
  admissible : ∀ i, Admitted x (G i)
  crude : ∀ i : ℕ, Slim x.strict (4*k) d (D*exp (e*i)) (G i)
  update : ∀ i : ℕ, Slim x.strict (4*k) d (D*exp (-(d*i))) (error x Z G i)
  measured : ∀ i : ℕ, ‖x.root (delta G i)‖ ≤ D*exp (-(d*i))

def impulse (x : Base β K p) (G : ℕ → Hilbert p) : ℕ → Hilbert p
  | 0 => delta G 0
  | i+1 => delta G (i+1) - x.step (delta G i)

theorem impulse_eq (x : Base β K p) (Z : Hilbert p) (G : ℕ → Hilbert p) (i : ℕ) :
    impulse x G (i+1) = error x Z G (i+1) - error x Z G i := by
  simp only [impulse,error,delta,map_sub]
  abel

theorem impulse_step (x : Base β K p) (G : ℕ → Hilbert p) (i : ℕ) :
    delta G (i+1) = x.step (delta G i) + impulse x G (i+1) := by
  rw [impulse]
  abel

theorem Sequence.difference (h : Sequence x k d D e Z G) (i : ℕ) :
    Admitted x (delta G i) :=
  (h.admissible _).sub (h.admissible _)

theorem Sequence.admitted (h : Sequence x k d D e Z G) (i : ℕ) :
    Admitted x (impulse x G i) := by
  cases i with
  | zero => exact h.difference 0
  | succ i => exact (h.difference _).sub (h.difference i).step

end

/-! A common exponential price for the starting difference and all
later changes of the prediction error. -/

section

def amplitude (d D e : ℝ) := D*(exp e+1) + D*(1+exp d)

theorem amplitude_pos (d e : ℝ) (hD : 0 < D) : 0 < amplitude d D e := by
  unfold amplitude
  positivity

theorem Sequence.growth (h : Sequence x k d D e Z G) (hk : 2 ≤ k) (i : ℕ) :
    Slim x.strict (4*k) d (D*(exp e+1)*exp (e*i)) (delta G i) := by
  rw [delta,sub_eq_add_neg]
  refine ((h.crude _).add (by omega) ((h.crude i).neg (by omega))).mono le_rfl (le_of_eq ?_)
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
  ring

theorem Sequence.impulse_bound (h : Sequence x k d D e Z G)
    (hk : 2 ≤ k) (hD : 0 ≤ D) (i : ℕ) :
    Slim x.strict (4*k) d (amplitude d D e*exp (-(d*i))) (impulse x G i) := by
  cases i with
  | zero =>
    simp only [impulse,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
    have ht := h.growth hk 0
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at ht
    exact ht.mono le_rfl (le_add_of_nonneg_right (by positivity))
  | succ i =>
    rw [impulse_eq x Z,sub_eq_add_neg]
    refine ((h.update (i+1)).add (by omega) ((h.update i).neg (by omega))).mono le_rfl ?_
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (show 0 ≤ D*(exp e+1) by positivity)) (Real.exp_pos _).le)
    have he : exp (-(d*i)) = exp d * exp (-(d*((i+1:ℕ):ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
