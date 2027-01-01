module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Estimate
import Mathlib.Tactic.Positivity

/-! Enlarging the polynomial budget and the uniform norm constant
does not change the coordinate maps, the seed or the shift. -/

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable {f : Frame x F} {N : ℕ}

theorem grow (h : C ≤ R) (hR : 0 ≤ R) (ha : a ≤ n) (r : ℕ) :
    C*(1+(r:ℝ))^a ≤ R*(1+(r:ℝ))^n :=
  mul_le_mul h (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)) ha)
    (by positivity) hR

def enlarge (w : f.Coordinates a N C) (ha : a ≤ n) (h : C ≤ R) (hR : 0 ≤ R) :
    f.Coordinates n N R where
  read := w.read
  same := w.same
  cost := fun r V hv => (w.cost r V hv).trans
    (mul_le_mul_of_nonneg_right (grow h hR ha r) (norm_nonneg _))
  support := w.support
  admitted := w.admitted
  right := w.right

variable [Nonempty A] {w : f.Coordinates a N C}

theorem enlarged_kernel {j : ℕ} (ha : a ≤ n) (h : C ≤ R) (hR : 0 ≤ R)
    (hj : j ≤ n) (hB : B ≤ R)
    (hk : ∀ (r : ℕ) (V : Hilbert p), Admitted x V → FixedOn x.strict r V →
      w.read r V = 0 → ∀ D : ℝ, NormLE p (4*k) D V → ∀ t : ℕ,
        NormLE p k (B*(1+(r:ℝ))^j*exp (-(d*t))*D) ((x.step^t) V)) :
    (enlarge w ha h hR).Kernel k d := by
  intro r V hv hr hz D ht t
  exact (hk r V hv hr hz D ht t).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (grow hB hR hj r) (Real.exp_pos _).le) (lpNorm_nonneg.trans ht.2))

theorem increase (hc : C ≤ R) (h : f.Crude k c C e) : f.Crude k c R e :=
  fun n z => (h n z).mono le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (norm_nonneg _))

omit [Nonempty A] in
theorem bound_inverse (hR : 0 ≤ R) (hd : 0 < d)
    (h : ∀ n : ℕ, ∀ z, ‖(f.shift⁻¹^n) z‖ ≤ R*‖z‖) :
    f.Inverse d R := by
  intro n z
  exact (h n z).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR
    (Real.one_le_exp (by positivity))) (norm_nonneg _))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
