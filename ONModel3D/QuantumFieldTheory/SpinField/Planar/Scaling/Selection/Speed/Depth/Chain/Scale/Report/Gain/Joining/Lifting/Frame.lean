module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Solution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move a finite column back by the inverse coordinate action and
forward by the physical step. In differences the forward and inverse
powers cancel exactly, even in the resonant band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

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

open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

section

/-- The coordinate space is allowed to include a split band.
Only the action on it, and no diagonalization of this action, is used. -/
structure Frame (x : Base β K p) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  seed : F →ₗ[ℝ] Hilbert p
  shift : F ≃ₗ[ℝ] F

namespace Frame

variable (f : Frame x F)

def defect (z : F) := x.step (f.seed z) - f.seed (f.shift z)

def column (z : F) (n : ℕ) :=
  (x.step^n) (f.seed ((f.shift⁻¹^n) z))

theorem column_zero (z : F) : f.column z 0 = f.seed z := by
  simp [column]

theorem column_add (z w : F) (n : ℕ) :
    f.column (z+w) n = f.column z n + f.column w n := by
  simp only [column,map_add]

theorem column_smul (a : ℝ) (z : F) (n : ℕ) :
    f.column (a • z) n = a • f.column z n := by
  simp only [column,map_smul]

omit [Nonempty A] in
theorem cancel (z : F) (n t : ℕ) :
    (f.shift⁻¹^(n+t)) ((f.shift^t) z) = (f.shift⁻¹^n) z := by
  rw [← mul_apply_eq_comp,pow_add,mul_assoc,inv_pow f.shift t,inv_mul_cancel,mul_one]

theorem start (z : F) (t : ℕ) :
    f.column ((f.shift^t) z) t = (x.step^t) (f.seed z) := by
  have hc := f.cancel z 0 t
  rw [zero_add,pow_zero,one_apply_eq_self] at hc
  rw [column,hc]

theorem delta_eq (z : F) (n : ℕ) :
    Spectrum.delta (f.column z) n = (x.step^n) (f.defect ((f.shift⁻¹^(n+1)) z)) := by
  have hc : f.shift ((f.shift⁻¹^(n+1)) z) = (f.shift⁻¹^n) z := by
    rw [← mul_apply_eq_comp,pow_succ',← mul_assoc,mul_inv_cancel,one_mul]
  rw [Spectrum.delta,column,column,pow_succ x.step,mul_apply_eq_comp,defect,hc,map_sub]

theorem adjusted (z : F) (t n : ℕ) :
    Spectrum.delta (fun i => f.column ((f.shift^t) z) (i+t)) n =
      (x.step^(n+t)) (f.defect ((f.shift⁻¹^(n+1)) z)) := by
  have ht := f.delta_eq ((f.shift^t) z) (n+t)
  rw [show n+t+1=n+1+t by omega,f.cancel] at ht
  simp only [Spectrum.delta] at ht ⊢
  rwa [show n+1+t=n+t+1 by omega]

end Frame

end

/-! Bound an adjusted sum starting at step t. The inverse cost is
paid in the summation index only, independently of t. -/

section

def charge (d C : ℝ) := C*(C*exp (d/2))

theorem charge_nonneg (d : ℝ) (hC : 0 ≤ C) : 0 ≤ charge d C := by
  unfold charge
  positivity

omit [NormedSpace ℝ F] in
theorem price (d C : ℝ) (n t : ℕ) (z : F) :
    C*exp (-(d*((n+t:ℕ):ℝ))) * (C*exp (d/2*((n+1:ℕ):ℝ))*‖z‖) =
      charge d C*exp (-(d*t))*‖z‖*exp (-(d/2*n)) := by
  unfold charge
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have he : exp (-(d*((n:ℝ)+t))) * exp (d/2*((n:ℝ)+1)) =
      exp (d/2)*exp (-(d*t))*exp (-(d/2*n)) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = C*C*‖z‖*(exp (-(d*((n:ℝ)+t))) * exp (d/2*((n:ℝ)+1))) := by ring
    _ = _ := by rw [he]; ring

namespace Frame

variable {f : Frame x F}

def Inverse (f : Frame x F) (d C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ z, ‖(f.shift⁻¹^n) z‖ ≤ C*exp (d/2*n)*‖z‖

def Decay (f : Frame x F) (k : ℕ) (d C : ℝ) : Prop :=
  ∀ (n : ℕ) (z : F), NormLE p k (C*exp (-(d*n))*‖z‖) ((x.step^n) (f.defect z))

theorem Decay.increment (h : f.Decay k d C) (hi : f.Inverse d C) (hC : 0 ≤ C)
    (z : F) (t n : ℕ) :
    NormLE p k (charge d C*exp (-(d*t))*‖z‖*exp (-(d/2*n)))
      (Spectrum.delta (fun i => f.column ((f.shift^t) z) (i+t)) n) := by
  rw [f.adjusted,← price d C]
  exact (h _ _).mono (mul_le_mul_of_nonneg_left (hi _ _) (by positivity))

theorem Decay.adjust (h : f.Decay k d C) (hi : f.Inverse d C) (hk : 2 ≤ k)
    (hd : 0 < d) (hC : 0 ≤ C) (z : F) (t : ℕ)
    (hv : Tendsto (f.column ((f.shift^t) z)) atTop (𝓝 V)) :
    NormLE p k (seriesCost (d/2) (charge d C)*exp (-(d*t))*‖z‖)
      ((x.step^t) (f.seed z) - V) := by
  let G := fun i => f.column ((f.shift^t) z) (i+t)
  have h₀ : G 0 = (x.step^t) (f.seed z) := by simp only [G,zero_add,f.start]
  have ht : Tendsto G atTop (𝓝 V) := hv.comp (tendsto_add_atTop_nat t)
  have hP := charge_nonneg d hC
  have hB := seriesCost_nonneg (half_pos hd) hP
  refine NormLE.reverse (limit_moment (by positivity) (ht.sub_const _) (.of_forall fun n => ?_))
  have hs := Spectrum.partial_cost (F := Spectrum.delta G) (half_pos hd)
    (by positivity) (by omega : 0 < k) (h.increment hi hC z t) n
  rw [Spectrum.sum_deltas,h₀] at hs
  exact hs.mono (le_of_eq (by unfold seriesCost; ring))

end Frame

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
